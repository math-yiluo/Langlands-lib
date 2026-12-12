import Langlands.Representation.Archimedean.CoverJacquetFrobeniusSmooth
import Langlands.Representation.Archimedean.CoverMinimalCompactHaar
import Langlands.Representation.Archimedean.HilbertIsometricGraph

/-! # The Hilbert graph of the Frobenius map at an imaginary exponent -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace _root_.Topology

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P) (hR : R.IsInnerType)
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "τ" => d.inducing.action
local notation "W" => d.inducing.Space
local notation "η" => P.hermitianDualExponent d.normalizedExponent
local notation "S" => P.inducedSmooth p τ η
local notation "H" => Lp W 2 ν
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "L" => d.frobeniusSectionEvaluation ν μ hP hR
local notation "e" => minimalCoverInducedCompactRestrictionEquiv p P hp τ hP η
local notation "J" => ContinuousMap.toLp (E := W) 2 ν ℂ

/-- The compact restriction of a normalized section as a Haar `L²` class. -/
def frobeniusSectionToLp : S →ₗ[ℂ] H :=
  (inducedFamilyCompactToLp p P hp τ ν).toLinearMap.comp (LinearEquiv.toLinearMap e)

local notation "i" => d.frobeniusSectionToLp ν hP
local notation "U" => HilbertIsometricGraph.closure i L

omit [SecondCountableTopology E] in
theorem frobeniusSectionToLp_apply (F : S) :
    i F = J (P.inducedSmoothTranslateCompact p F 1) := by
  change J (inducedFamilyCompactRightWord p P hp τ [] (e F)) = _
  congr 1
  ext k
  simp only [inducedFamilyCompactRightWord_nil_apply, minimalCoverInducedCompactRestrictionEquiv_apply]
  change F.val (k : E) = F.val ((1 : E)⁻¹ * (k : E))
  rw [inv_one, one_mul]

omit [SecondCountableTopology E] in
private theorem inner_sectionToLp {ξ : P.ComplexDual}
    (J₁ : P.inducedSmooth p τ ξ) (F : S) :
    ⟪J (P.inducedSmoothTranslateCompact p J₁ 1), i F⟫_ℂ =
      ∫ k : K, ⟪J₁.val k, F.val k⟫_ℂ ∂ν := by
  rw [d.frobeniusSectionToLp_apply ν hP F, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν
    (P.inducedSmoothTranslateCompact p J₁ 1), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν
    (P.inducedSmoothTranslateCompact p F 1)] with k h₁ h₂
  rw [h₁, h₂]
  change ⟪J₁.val ((1 : E)⁻¹ * (k : E)), F.val ((1 : E)⁻¹ * (k : E))⟫_ℂ =
    ⟪J₁.val k, F.val k⟫_ℂ
  rw [inv_one, one_mul]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)] in
private theorem val_cast_section {ξ ξ' : P.ComplexDual} (h : ξ = ξ')
    (F : P.inducedSmooth p τ ξ) :
    (cast (congrArg (fun z => ↥(P.inducedSmooth p τ z)) h) F).val = F.val := by
  subst ξ'
  rfl

omit [SecondCountableTopology E] in
include hR in
private theorem norm_sectionToLp_translate (hη : η = P.hermitianDualExponent η)
    (g : E) (F : S) :
    ‖i (P.inducedSectionLeftTranslate p τ η g F)‖ = ‖i F‖ := by
  let F' := cast (congrArg (fun z => ↥(P.inducedSmooth p τ z)) hη) F
  have hF' : F'.val = F.val := d.val_cast_section hη F
  have hF : Continuous F.val := by
    obtain ⟨D, hD, hc, _⟩ := F.property.1
    rw [← hD]
    exact hc []
  have h := P.coverCompactHermitianPairing_translate p hp ν hR τ d.inducing_unitary
    η F F' hF (hF' ▸ hF) g⁻¹
  simp only [ParabolicPair.coverCompactHermitianPairing, hF'] at h
  have hdiag (A : S) : ⟪i A, i A⟫_ℂ = ∫ k : K, ⟪A.val k, A.val k⟫_ℂ ∂ν := by
    nth_rw 1 [d.frobeniusSectionToLp_apply ν hP A]
    exact d.inner_sectionToLp ν hP A A
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [hdiag, hdiag]
  exact congrArg (fun z : ℂ => Real.sqrt z.re) h

private def translation (g : E) : S ≃ₗ[ℂ] S :=
  { P.inducedSectionLeftTranslate p τ η g with
    invFun := P.inducedSectionLeftTranslate p τ η g⁻¹
    left_inv := fun F => Subtype.ext (funext fun x => by
      change F.val (g⁻¹ * ((g⁻¹)⁻¹ * x)) = F.val x
      rw [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul])
    right_inv := fun F => Subtype.ext (funext fun x => by
      change F.val ((g⁻¹)⁻¹ * (g⁻¹ * x)) = F.val x
      rw [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]) }

omit [SecondCountableTopology E] in
private theorem sectionToLp_compact_translate (k : K) (F : S) :
    i (d.translation k F) = compactLeftRegular ν k (i F) := by
  rw [d.frobeniusSectionToLp_apply ν hP, d.frobeniusSectionToLp_apply ν hP,
    compactLeftRegular_toLp]
  congr 1
  ext x
  change F.val ((k : E)⁻¹ * ((1 : E)⁻¹ * (x : E))) =
    F.val ((1 : E)⁻¹ * ((k⁻¹ * x : K) : E))
  simp only [inv_one, one_mul, Subgroup.coe_mul, Subgroup.coe_inv]

set_option maxHeartbeats 800000 in
/-- The first coordinate of the unitary Frobenius graph section gives a
bounded compact-equivariant map to covariant Haar square-integrable sections.
A smooth section with that Haar class evaluates to the original Hilbert vector. -/
theorem exists_frobeniusLpSection_of_imaginary (hη : η = P.hermitianDualExponent η) :
    ∃ B : π.Space →L[ℂ] H,
      (∀ k : K, ∀ v, B (π.action (k : E) v) = compactLeftRegular ν k (B v)) ∧
      (∀ v, B v ∈ minimalCompactHaar p P hP τ ν) ∧
      ∀ v F, i F = B v → L F = v := by
  let D := HilbertIsometricGraph.inclusion i L
  let Q := HilbertIsometricGraph.snd i L
  let P₁ := HilbertIsometricGraph.fst i L
  have hd : DenseRange D := HilbertIsometricGraph.denseRange_inclusion i L
  have hdL : DenseRange L := by
    intro v
    apply closure_mono _ (R.denseRange_coverCompactFiniteInclusion p hp π ν μ v)
    rintro _ ⟨w, rfl⟩
    exact d.exists_frobeniusSectionEvaluation_eq_compactFinite ν μ hP hR w
  obtain ⟨b, s, hb, hs, hEq⟩ := HilbertIsometricGraph.exists_equivariantSection π.action
    π.unitary π.irreducible hdL d.translation (d.norm_sectionToLp_translate ν hP hR hη)
    (fun g F => d.frobeniusSectionEvaluation_translate ν μ hP hR F g)
  refine ⟨P₁.comp s, ?_, ?_, ?_⟩
  · intro k v
    have hK (z : U) : P₁ (b (k : E) z) = compactLeftRegular ν k (P₁ z) := by
      refine hd.induction_on z (isClosed_eq (P₁.continuous.comp (b (k : E)).continuous)
        ((compactLeftRegular ν k).continuous.comp P₁.continuous)) ?_
      intro F
      simpa only [D, P₁, hb, HilbertIsometricGraph.fst_inclusion] using
        d.sectionToLp_compact_translate ν hP k F
    change P₁ (s (π.action (k : E) v)) = compactLeftRegular ν k (P₁ (s v))
    rw [hEq, hK]
  · intro v
    change P₁ (s v) ∈ minimalCompactHaar p P hP τ ν
    refine hd.induction_on (s v)
      ((isClosed_minimalCompactHaar p P hP τ ν).preimage P₁.continuous) ?_
    intro F
    exact inducedFamilyCompactToLp_mem_minimalCompactHaar p P hp hP τ ν (e F)
  · intro v F hF
    apply (R.denseRange_coverCompactFiniteInclusion p hp π ν μ).eq_of_inner_right ℂ
    intro w
    let c := J (P.inducedSmoothTranslateCompact p
      (d.frobeniusSectionAt ν μ hP d.normalizedExponent w) 1)
    have htest (z : U) : ⟪j w, Q z⟫_ℂ = ⟪c, P₁ z⟫_ℂ := by
      refine hd.induction_on z
        (isClosed_eq (continuous_const.inner Q.continuous) (continuous_const.inner P₁.continuous)) ?_
      intro A
      change ⟪j w, L A⟫_ℂ = ⟪c, i A⟫_ℂ
      rw [d.inner_sectionToLp ν hP, frobeniusSectionEvaluation]
      have h := d.inner_frobeniusHilbertLift_translate ν μ hP hR (e A) 1 w
      simpa only [map_one, one_apply_eq_self, inv_one, one_mul, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
        minimalCoverInducedCompactRestrictionEquiv_apply] using h
    change i F = P₁ (s v) at hF
    calc
      ⟪j w, L F⟫_ℂ = ⟪c, i F⟫_ℂ := htest (D F)
      _ = ⟪j w, v⟫_ℂ := by rw [hF, ← htest, show Q (s v) = v from hs v]

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
