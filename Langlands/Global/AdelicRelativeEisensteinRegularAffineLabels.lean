import Langlands.Global.AdelicRelativeBruhatExponentSigns
import Langlands.Global.AdelicBruhatSummandConstantTermFibreProof
import Langlands.Global.AdelicBruhatSummandExponentExpansion
import Langlands.Global.AdelicEisensteinImaginaryContinuation

/-! # Signed affine expansions in the regular chamber of a relative Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions StandardParabolicFamily
  Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private local instance (𝓕 : StandardParabolicFamily F G) : Mono 𝓕.i.hom.hom.left :=
  𝓕.maximalSplit.isSplitSubtorus.mono
private local instance (𝓕 : StandardParabolicFamily F G) : Fintype (relativeWeylGroup 𝓕.i) :=
  @Fintype.ofFinite _ (𝓕.connectedReductive.finite_relativeWeylGroup 𝓕.i 𝓕.maximalSplit)
private local instance (𝓕 : StandardParabolicFamily F G) (L : StandardIndex F G 𝓕.i 𝓕.ν) :
    Mono (CommGroupScheme.groupHom (𝓕.f L)).hom.hom.left :=
  (𝓕.rootPresentation L).mono_groupHom_f

variable {𝓕 : StandardParabolicFamily F G} (E : RelativeRootReflectionData 𝓕.i)
  {I Q R : StandardIndex F G 𝓕.i 𝓕.ν} (hIQ : I ≤ Q) (hRQ : R ≤ Q) (t : NestedLeviParabolic 𝓕 I Q)
  {K : Subgroup (AdelicGroupPoints F G)} (hBot : IsIwasawaCompact (𝓕.p 𝓕.bot) K)
  (hKmax : IsMaximalCompactSubgroup F G K)
  (hLevi : ∀ L : StandardIndex F G 𝓕.i 𝓕.ν, IsMaximalCompactSubgroup F (𝓕.M L)
    (K.comap (map F (𝓕.M L) G (𝓕.l L ≫ 𝓕.p L)).toMonoidHom))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "Points" => AdelicGroupPoints F G
local notation "Param" L => ComplexCharacterParameter F (𝓕.P L)
local notation "r" => 𝓕.rootPresentation I
local notation "hAI" => (𝓕.isCompatible I).splitComponent.1.1.1
local notation "hT" => 𝓕.maximalSplit.isSplitSubtorus.1

/-- The constant term of the relative series along `R` on a sufficiently regular
ambient chamber has signed affine labels from the Bruhat fibre of the identity. -/
def RelativeEisensteinRegularAffineLabelsStatement : Prop :=
  have := hIQ
  have := hRQ
  have := hKmax
  have := hLevi
  have := hrho
  ∀ (φ : Points → ℂ), IsSquareIntegrableInducedForm K hBot.isCompact rho hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth) (𝓕.p I) (𝓕.iU I) (𝓕.l I) φ →
    ∃ (a : 𝓕.AffineExponentLabels I R) (n : ℕ) (B : ℝ),
      𝓕.HasAffineEdgeSigns E Q.val I R a ∧
      ∀ lam : Param I, (r).IsRegularParameter hAI hT B lam →
        ∃ g : Fin a.size → Points → ℂ,
          (∀ j, 𝓕.HasPolynomialOrbit R (a.label j lam) n (g j)) ∧
          𝓕.constantTerm R (t.relativeEisensteinSeries
            ((𝓕.isIwasawaCompact_of_bot hBot I).parameterTwist φ lam)) = ∑ j, g j

set_option maxHeartbeats 4200000 in
theorem relativeEisensteinRegularAffineLabels :
    RelativeEisensteinRegularAffineLabelsStatement E hIQ hRQ t hBot hKmax hLevi rho hsmooth hrho := by
  intro φ hφ
  obtain ⟨b₀⟩ := 𝓕.nonempty_standardBruhatConstantTermData I Q
  obtain ⟨b⟩ := 𝓕.nonempty_standardBruhatConstantTermData I R
  let bQ := b₀.withIdentityLift
  let hK (L : StandardIndex F G 𝓕.i 𝓕.ν) := 𝓕.isIwasawaCompact_of_bot hBot L
  let hMin := hK (𝓕.indexOfSimpleRoots ∅)
  let W (w : b.Index) := w.val ∈ doubleCoset bQ.system (𝓕.simpleRootsOfIndex Q)
    (𝓕.simpleRootsOfIndex I) 1
  have hK₀ : IsIwasawaCompact (𝓕.p ⟨∅, Set.empty_subset _⟩) K := hBot
  have hDec (w : b.Index) := 𝓕.exists_nonzero_isAutomorphicExponentDecomposition
    K hKmax hK₀ hLevi rho hsmooth hrho (b.sourceIndex w) (𝓕.constantTerm (b.sourceIndex w) φ)
    (constantTermAutomorphy F G 𝓕 _ rho hsmooth hrho I (b.sourceIndex w) (b.sourceIndex_le w) φ hφ.1)
  choose es f deg hEs hNe hDeg using hDec
  let X := Σ w : {w : b.Index // W w}, ↥(es w.val)
  let e := (Fintype.equivFin X).symm
  let L (x : X) := (b.piece x.1.val).exponentSlope (b.targetIndex_le x.1.val) (b.targetLeviRetraction x.1.val)
  let c (x : X) := (b.piece x.1.val).exponentOffset (b.targetIndex_le x.1.val) (b.targetLeviRetraction x.1.val)
    (x.2.val + halfModulusParameter F (𝓕.P (b.sourceIndex x.1.val)))
  let a : 𝓕.AffineExponentLabels I R := ⟨Fintype.card X, L ∘ e, c ∘ e⟩
  let n := Finset.univ.sup deg
  obtain ⟨Bf, hBf⟩ := bruhatSummandConstantTermFibre F G 𝓕 I Q R hRQ bQ b K hMin hKmax
    rho hsmooth hrho φ hφ.1
  obtain ⟨Ba, hBa⟩ := standardBruhatConstantTerm b (hK I) hMin r hAI hT
    rho hsmooth hKmax hrho φ hφ.1
  refine ⟨a, n, max Bf Ba, ?_, ?_⟩
  · intro j α hα hnα H hRoot hcoroot hEdge
    let x := e j
    let w := x.1.val
    let mu := x.2.val
    let : Fintype (SimpleRoot 𝓕.i 𝓕.ν) :=
      (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).fintype
    let : Fintype (𝓕.OmittedLeviSimpleRoot 𝓕.top (b.targetIndex w)) := Fintype.ofFinite _
    obtain ⟨y, hy, hyRes, hyZero, -⟩ := squareIntegrableBruhatExponentSigns F G 𝓕 K
      hKmax hLevi hBot rho hsmooth hrho I R φ hφ b w (es w) (f w) (hEs w)
      mu x.2.property (hNe w mu x.2.property)
    exact relativeBruhatExponentSigns E bQ b w hIQ x.1.property mu y hy hyRes hyZero
      α hα hnα H hRoot hcoroot hEdge
  · intro lam hlam
    have hb := hBa lam (isRegularParameter_mono r hAI hT (le_max_right _ _) hlam)
    have hsplit (w : b.Index) := b.summand_exponentExpansion hMin rho hsmooth hrho φ hφ.1 w
      (es w) (f w) (hEs w) n
      (fun mu hmu => (hDeg w mu hmu).mono (Finset.le_sup (f := deg) (Finset.mem_univ w)))
      lam (hb.1 w) (hb.2.1 w)
    choose g hGor hSum using hsplit
    let v (x : X) := g x.1.val x.2.val
    refine ⟨fun j => v (e j), fun j => hGor (e j).1.val (e j).2.val (e j).2.property, ?_⟩
    rw [← b₀.identitySummand_eq_relativeSeries hIQ hK t hφ.1.1 lam]
    have hf := (hBf lam (isRegularParameter_mono r hAI hT (le_max_left _ _) hlam)
      bQ.identityWeylIndex).2
    rw [hf, Equiv.sum_comp e v, Fintype.sum_sigma]
    rw [Finset.sum_subtype (Finset.univ.filter W) (p := W) (by simp)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hSum w]
    exact (Finset.sum_coe_sort (es w) (g w)).symm

end Langlands.Global
