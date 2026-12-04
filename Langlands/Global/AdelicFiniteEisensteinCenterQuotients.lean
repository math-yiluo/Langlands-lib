import Langlands.Global.AdelicEisensteinCenterPolynomial
import Langlands.Global.AdelicContinuedEisensteinCenterMonicEquation
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinRegularizedPairingSpectralSeparation
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof

/-! # A finite coefficient algebra for continued Eisenstein series -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic Algebra.EnvelopingCharacterShift

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (P : StandardIndex F G fam.i fam.ν)
  (r : ParabolicRootPresentation (fam.p P) (fam.l P) (fam.a P))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A P).toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p P) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "M" => fam.M P
local notation "hsM" => fam.leviSmooth P
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "GA" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (fam.P P)
local notation "V" => InfinitePlotSmoothFunctions F G
local notation "Z" => AdelicEnvelopingCenter F G hs
local notation "ZM" => AdelicEnvelopingCenter F M hsM
local notation "LM" => AdelicComplexLieAlgebra F M hsM
local notation "δ" => fun lam : Λ => plotSmoothCharacterDifferential F M hsM
  (leviParameterCharacter F (fam.l P) lam)
local notation "Act" => plotSmoothCenterAction F G hs hc
local notation "VF" => FinitePlotSmoothRationalFunctions F G

/-- The product of shifted finite Levi quotients controls right inverses of centre
operators simultaneously on a finite family of continued Eisenstein series. -/
def FiniteEisensteinCenterQuotientsStatement : Prop :=
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ {I : Type} [Fintype I] (v : I → GA → ℂ),
    (∀ i, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc
      (fam.p P) (fam.iU P) (fam.l P) (v i)) →
    ∀ (E : I → Λ → GA → ℂ) (D : I → Set Λ),
      (∀ i g, IsMeromorphicInCoordinatesOn (fun lam => E i lam g) (D i)) →
      (∀ i, ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
        E i lam = hK.eisensteinSeries (v i) lam) →
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Module.Finite ℂ B)
        (q : Λ → Z →ₐ[ℂ] B),
        (∀ {X : Type} [TopologicalSpace X] (ξ : X → Λ),
          (∀ L : Λ →ₗ[ℝ] ℂ, Continuous (fun x => L (ξ x))) →
          ∀ (z : Z) (L : B →ₗ[ℂ] ℂ), Continuous fun x => L (q (ξ x) z)) ∧
        ∀ lam ∈ ⋂ i, D i,
          (∀ i, IsAdelicSmoothFunction F G (E i lam)) ∧
          ∀ z : Z, q lam z = 1 → ∃ w : Z,
            ∀ i (b : Gf) (hb : functionInfiniteSlice F G (E i lam) b ∈ V),
              Act (z * w) ⟨_, hb⟩ = (⟨_, hb⟩ : V)

set_option maxHeartbeats 2700000 in
theorem finiteEisensteinCenterQuotients :
    FiniteEisensteinCenterQuotientsStatement fam P r hA hT hK rho hs hc := by
  classical
  intro hN hρ hmax I _ v hv E D hE hReg
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F M hsM
  let := smoothLieGroup F M hsM
  let : LieGroup 𝓘(ℝ, smoothModel F (fam.leviDim P)) (minSmoothness ℝ 3) M∞ :=
    LieGroup.of_le (n := ∞) (by simp)
  have hQ (i : I) := eisensteinCenterPolynomial parabolicLeviCenterRestriction
    eisensteinMeromorphicContinuation F G fam P r hA hT K hK hmax rho hN hρ hs hc
    (v i) (hv i).1 (E i) (D i) (hE i) (hReg i)
  choose transfer J hTransfer hJ hbr hQ using hQ
  let B := ∀ i, ZM ⧸ J i
  let q₀ (lam : Λ) (i : I) : Z →ₐ[ℂ] ZM ⧸ J i :=
    (Ideal.Quotient.mkₐ ℂ (J i)).comp ((centerShift (δ lam) (hbr i lam)).comp (transfer i))
  let q (lam : Λ) : Z →ₐ[ℂ] B := AlgHom.pi (q₀ lam)
  let : ∀ i, Module.Finite ℂ (ZM ⧸ J i) := hJ
  let : Module.Finite ℂ B := Module.Finite.pi
  refine ⟨B, inferInstance, inferInstance, inferInstance, q, ?_, ?_⟩
  · intro X _ ξ hξ z L
    obtain ⟨δ₀, hδ₀⟩ := adelicParameterCharacterDifferential F M (fam.P P)
      (fam.isCompatible P).levi.isConnectedReductive hsM (fam.l P)
    have hδ (X : LM) : Continuous fun x => δ (ξ x) X := by
      simp_rw [← hδ₀]
      exact hξ (((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) X).comp δ₀).restrictScalars ℝ)
    have hCoord (i : I) :
        Continuous fun x => (L.comp (LinearMap.single ℂ (fun j => ZM ⧸ J j) i)) (q₀ (ξ x) i z) :=
      continuous_centerShift_observation (fun x => δ (ξ x)) (fun x => hbr i (ξ x))
        hδ (Ideal.Quotient.mkₐ ℂ (J i)) (transfer i z) _
    have hSum (x : X) : L (q (ξ x) z) =
        ∑ i, (L.comp (LinearMap.single ℂ (fun j => ZM ⧸ J j) i)) (q₀ (ξ x) i z) := by
      let f (i : I) := q₀ (ξ x) i z
      change L f = ∑ i, L (LinearMap.single ℂ (fun j => ZM ⧸ J j) i (f i))
      rw [← map_sum]
      exact congrArg L (LinearMap.sum_single_apply (fun j => ZM ⧸ J j) f).symm
    simp_rw [hSum]
    exact continuous_finsetSum _ fun i _ => hCoord i
  · intro lam hlam
    have hSm (i : I) : IsAdelicSmoothFunction F G (E i lam) :=
      (eisensteinHolomorphyAutomorphy (fam.iU P) r hA hT hK rho hs hc
        eisensteinMeromorphicContinuation fam.connectedReductive (fam.isUnipotentRadical P)
        hmax hN hρ (v i) (hv i).1 (E i) (D i) (hE i) (hReg i) lam (mem_iInter.mp hlam i)).2.1
    refine ⟨hSm, fun z hz => ?_⟩
    obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible P).parabolic
    let s := e.symm lam
    have hRel (i : I) := hQ i z e
    choose k c hk hDiff hconst hR using hRel
    have hc₀ (i : I) : c i 0 s ≠ 0 := by
      apply hconst i s
      have h := congrFun hz i
      change q₀ lam i z = 1 at h
      change q₀ (e s) i z = 1
      simpa only [s, e.apply_symm_apply] using h
    have hLam (i : I) : e s ∈ D i := by
      simpa only [s, e.apply_symm_apply] using mem_iInter.mp hlam i
    choose f hf hsum using fun i => hR i s (hLam i)
    let : AddCommGroup VF := Module.addCommMonoidToAddCommGroup ℂ
    let act : Z →ₐ[ℂ] Module.End ℂ VF := (adelicEnvelopingAction F G hs hc).comp (Subalgebra.val Z)
    have hPower (i : I) : ∑ j ∈ Finset.range (k i), c i j s • act (z ^ j) (f i) = 0 := by
      simpa only [act, AlgHom.comp_apply, map_pow, Subalgebra.val_apply] using hsum i
    obtain ⟨w, hw⟩ := exists_mul_action_eq_self_of_finite_power_relations act z f k
      (fun i j => c i j s) hk hc₀ hPower
    refine ⟨w, fun i b hb => ?_⟩
    have hSlice : finitePlotSmoothSlice F G b (f i) = ⟨_, hb⟩ := by
      apply Subtype.ext
      funext x
      rw [finitePlotSmoothSlice_apply, hf i, show e s = lam from e.apply_symm_apply _]
      rfl
    let := smoothChartedSpace F G hs
    let := smoothLieGroup F G hs
    let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
    have he := congrArg (finitePlotSmoothSlice F G b) (hw i)
    change finitePlotSmoothSlice F G b
      (finitePlotSmoothEnvelopingAction F G hs hc (z * w).val (f i)) = _ at he
    rw [finitePlotSmoothSlice_envelopingAction, hSlice] at he
    exact he

end Langlands.Global
