import Langlands.Global.AdelicIntertwiningTubeExpansion
import Langlands.Global.AdelicIntertwiningCocycleProof
import Langlands.Global.AdelicIntertwiningImaginaryIsometryReduction
import Langlands.Global.AdelicWeylFamilyCounting
import Langlands.Global.AdelicIntertwiningConvolution
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction

/-! # Composition of the actual operators on common convergence tubes -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Langlands.Global
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Aubert.General.RationalPointFamily

/-- Concatenate the output vectors of finitely many expansions. The common
domain contains the intersection of all their specified regions. -/
theorem HasMeromorphicExpansionOn.combine {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] {P : (Y → ℂ) → Prop} {m : ℕ}
    {f : Fin m → X → Y → ℂ} {T : Fin m → Set X}
    (h : ∀ i, HasMeromorphicExpansionOn P (f i) (T i)) :
    ∃ (k : ℕ) (v : Fin k → Y → ℂ) (b : Fin m → Fin k → X → ℂ) (D : Set X),
      (∀ j, P (v j)) ∧ (∀ i j, IsMeromorphicInCoordinatesOn (b i j) D) ∧
      (⋂ i, T i) ⊆ D ∧ ∀ i, ∀ x ∈ T i, ∀ y, f i x y = ∑ j, b i j x * v j y := by
  classical
  unfold HasMeromorphicExpansionOn at h
  choose k v c E hv hc hT he using h
  let D := ⋂ i, ⋂ _ : Fin (k i), E i
  have hd : IsOpenDenseInCoordinates D :=
    isOpenDenseInCoordinates_iInter fun i => (isMeromorphicInCoordinatesOn_iInter_fin (hc i)).1
  refine ⟨_, combinedFamily k v, combinedCoeff k c, D, fun j => hv _ _, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : (finSigmaFinEquiv.symm j).1 = i
    · have hm := ((isMeromorphicInCoordinatesOn_iInter_fin (hc (finSigmaFinEquiv.symm j).1)).2
        (finSigmaFinEquiv.symm j).2).mono' hd (iInter_subset (fun i => ⋂ _ : Fin (k i), E i) _)
      convert hm using 1
      funext x
      simp [combinedCoeff, hij]
    · convert isMeromorphicInCoordinatesOn_zero hd using 1
      funext x
      simp [combinedCoeff, hij]
  · exact fun x hx => mem_iInter.mpr fun i => mem_iInter.mpr fun _ => hT i (mem_iInter.mp hx i)
  · intro i x hx y
    rw [sum_combinedCoeff_mul, he i x hx y]

namespace StandardParabolicFamily
attribute [local instance] isClosedImmersion_p
variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hK : ∀ I, IsIwasawaCompact (fam.p I) K)
    {I J L : StandardIndex F G fam.i fam.ν} (n n' : normalizerPoints fam.i)
    (c : fam.M J ⟶ fam.M I) (c' : fam.M L ⟶ fam.M J)
    (π : fam.P J ⟶ fam.M J) (π' : fam.P L ⟶ fam.M L)
    [Fintype (relativeWeylGroup fam.i)]
    [∀ B, Mono (CommGroupScheme.groupHom (fam.f B)).hom.hom.left]
local notation "Ad" => AdelicGroupPoints F G

/-- Composition on the intersection of the three inverted-root tubes, with
the second tube pulled back by the first Weyl parameter. -/
def IsTubeCocycle (φ : Ad → ℂ) (R : ℝ) : Prop :=
  ∀ lam, fam.IsInvertedRootRegular I n R lam → fam.IsInvertedRootRegular I (n' * n) R lam →
    fam.IsInvertedRootRegular J n' R (weylParameter (fam.l I) c π lam) →
    (hK I).intertwiningOperator (hK L) (fam.iU I) (fam.l I) (fam.iU L) (c' ≫ c) π'
      (n' * n).val φ lam =
    (hK J).intertwiningOperator (hK L) (fam.iU J) (fam.l J) (fam.iU L) c' π' n'.val
      ((hK I).intertwiningOperator (hK J) (fam.iU I) (fam.l I) (fam.iU J) c π n.val φ lam)
      (weylParameter (fam.l I) c π lam)

variable (hKmax : IsMaximalCompactSubgroup F G K)
    (hLevi : ∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hρ : IsClosedSubgroup rho)

include hKmax hLevi hρ in
/-- On sufficiently deep simultaneous tubes the actual untwisted integrals
satisfy the cocycle relation. -/
theorem exists_tubeCocycle
    (hw : IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) n.val c)
    (hw' : IsWeylConjugation (fam.p J) (fam.l J) (fam.p L) (fam.l L) n'.val c')
    (hπ : fam.l J ≫ π = 𝟙 (fam.M J)) (hπ' : fam.l L ≫ π' = 𝟙 (fam.M L))
    (φ : Ad → ℂ) (hφ : fam.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho I φ) :
    ∃ R : ℝ, fam.IsTubeCocycle hK n n' c c' π π' φ R := by
  classical
  obtain ⟨R, _, k, v, b, D, hv, hb, hD, he⟩ :=
    fam.exists_intertwiningTubeExpansion hK n hKmax hLevi rho hs hρ c π hw hπ φ hφ
  obtain ⟨S, _, l, u, a, U, _, ha, hU, hu⟩ := fam.exists_intertwiningTubeExpansion hK (n' * n)
    hKmax hLevi rho hs hρ (c' ≫ c) π' (hw'.trans hw) hπ' φ hφ
  choose T hi hT using fun i => fam.exists_intertwiningTubeExpansion hK n' hKmax hLevi
    rho hs hρ c' π' hw' hπ' (v i) (hv i)
  obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible J).parabolic
  let : FiniteDimensional ℂ (ComplexCharacterParameter F (fam.P J)) := LinearEquiv.finiteDimensional e
  obtain ⟨r, w, q, E, _, hq, hE, hwq⟩ := HasMeromorphicExpansionOn.combine hT
  obtain ⟨B, hB⟩ := (finite_range T).bddAbove
  refine ⟨max (max R S) B, fun lam h₁ h₃ h₂ => ?_⟩
  let y := weylParameter (fam.l I) c π lam
  have hR : fam.IsInvertedRootRegular I n R lam := fun x hx =>
    ((le_max_left R S).trans (le_max_left _ B)).trans_lt (h₁ x hx)
  have hS : fam.IsInvertedRootRegular I (n' * n) S lam := fun x hx =>
    ((le_max_right R S).trans (le_max_left _ B)).trans_lt (h₃ x hx)
  have hy (i) : fam.IsInvertedRootRegular J n' (T i) y := fun x hx =>
    ((hB (mem_range_self i)).trans (le_max_right (max R S) B)).trans_lt (h₂ x hx)
  have hcoc := intertwiningCocycle F G (fam.P I) (fam.M I) (fam.U I) (fam.P J) (fam.M J)
    (fam.U J) (fam.P L) (fam.M L) (fam.U L) (fam.A I) (fam.A J) (fam.p I) (fam.iU I)
    (fam.l I) (fam.a I) (fam.rootPresentation I)
    (fam.isCompatible I).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1
    (fam.p J) (fam.iU J) (fam.l J) (fam.a J) (fam.rootPresentation J)
    (fam.isCompatible J).splitComponent.isCentralSplitTorus.1.1 fam.maximalSplit.isSplitSubtorus.1 π
    (fam.p L) (fam.iU L) (fam.l L) π' n.val n'.val c c' fam.connectedReductive
    (fam.isUnipotentRadical I) (fam.isUnipotentRadical J) (fam.isCompatible L).parabolic
    (fam.isUnipotentRadical L) (fam.isCompatible L).levi (fam.isIso_subgroupMultiplication_levi_radical L)
    hπ hπ' hw hw' K (hK I) (hK J) (hK L) rho hs (adelicDifferentialCommutator_of_smooth F G hs)
    φ hKmax hρ hφ k v b D hv hb
    ⟨R, fun z hz => he z (fam.isInvertedRootRegular_of_isRegularParameter n hz)⟩ r w q E hq
    (fun i => ⟨T i, fun z hz => hwq i z (fam.isInvertedRootRegular_of_isRegularParameter n' hz)⟩)
    l u a U ha ⟨S, fun z hz => hu z (fam.isInvertedRootRegular_of_isRegularParameter (n' * n) hz)⟩
    lam ⟨hD hR, hU hS⟩ (hE (mem_iInter.mpr hy))
  funext g
  rw [hu lam hS g, hcoc g, funext (he lam hR)]
  refine Eq.trans ?_ ((hK J).intertwiningOperator_sum_mul (hK L) (fam.iU J) (fam.l J)
    (fam.iU L) c' π' n'.val v (fun i => b i lam) y g (fun i => hi i y (hy i) g)).symm
  exact Finset.sum_congr rfl fun i _ => congrArg (b i lam * ·) (hwq i y (hy i) g).symm

end StandardParabolicFamily
end Langlands.Global
