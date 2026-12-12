import Langlands.Representation.Archimedean.CoverJacquetFrobeniusUnitaryGraph
import Langlands.Representation.Archimedean.CoverCompactL2DerivativeRepresentatives

/-! # Smooth Frobenius surjectivity at an imaginary exponent -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean MeasureTheory Multiplicative

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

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

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "γ" => R.compactOneParameter p
local notation "τ" => d.inducing.action
local notation "W" => d.inducing.Space
local notation "η" => P.hermitianDualExponent d.normalizedExponent
local notation "S" => P.inducedSmooth p τ η
local notation "H" => Lp W 2 ν
local notation "L" => d.frobeniusSectionEvaluation ν μ hP hR
local notation "e" => minimalCoverInducedCompactRestrictionEquiv p P hp τ hP η

section Compact

variable [CompactSpace (R.coverMaximalCompact p)]

local notation "D" => R.coverCompactLeftWordDerivative p

include hp in
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem leftWord_eq_inverseOrbit (u : C(K, π.Space)) (hu : IsSmoothAlong γ u)
    (horbit : ∀ k : K, u k = π.action (k : E)⁻¹ (u 1)) (w : List 𝔨) (k : K) :
    D w u k = π.action (k : E)⁻¹ (D w u 1) := by
  induction w generalizing k with
  | nil => exact horbit k
  | cons X w ih =>
    have h := (R.coverCompactLeftWordDerivative_properties p hp u hu w).2 X
    have h₁ : HasDerivAt (fun t : ℝ => D w u (γ X (ofAdd t))) (D (X :: w) u 1) 0 := by
      simpa only [comp_def, ContinuousMap.evalCLM_apply, compactLeftTranslate_apply, mul_one] using
        (ContinuousMap.evalCLM ℝ (1 : K)).hasFDerivAt.comp_hasDerivAt 0 h
    have hk : HasDerivAt (fun t : ℝ => D w u (γ X (ofAdd t) * k)) (D (X :: w) u k) 0 := by
      simpa only [comp_def, ContinuousMap.evalCLM_apply, compactLeftTranslate_apply] using
        (ContinuousMap.evalCLM ℝ k).hasFDerivAt.comp_hasDerivAt 0 h
    apply hk.unique
    have h' := ((π.action (k : E)⁻¹).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    symm
    change π.action (k : E)⁻¹ (D w u (γ X (ofAdd t))) = D w u (γ X (ofAdd t) * k)
    rw [ih (γ X (ofAdd t)), ih (γ X (ofAdd t) * k)]
    rw [Subgroup.coe_mul, mul_inv_rev, map_mul]
    rfl

/-- Lift the values at the identity of the compact left derivatives to Haar `L²`. -/
def frobeniusLpLeftDerivatives (B : π.Space →L[ℂ] H) (u : C(K, π.Space)) :
    List 𝔨 → H :=
  fun w => B (D w u 1)

end Compact

set_option maxHeartbeats 850000 in
/-- The value at the identity of a smooth compact inverse orbit is in the image
of the imaginary-exponent Frobenius map. -/
theorem exists_frobeniusSectionEvaluation_of_imaginary [CompactSpace (R.coverMaximalCompact p)]
    (hη : η = P.hermitianDualExponent η) (u : C(K, π.Space)) (hu : IsSmoothAlong γ u)
    (horbit : ∀ k : K, u k = π.action (k : E)⁻¹ (u 1)) : ∃ F : S, L F = u 1 := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : T2Space K := inferInstance
  let : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨B, hB, hcov, heval⟩ := d.exists_frobeniusLpSection_of_imaginary ν μ hP hR hη
  let D (w : List 𝔨) := R.coverCompactLeftWordDerivative p w u
  let U := d.frobeniusLpLeftDerivatives ν B u
  have hU : R.IsCoverCompactL2LeftDerivativeFamily p ν U := by
    intro X w
    have h := (R.coverCompactLeftWordDerivative_properties p hp u hu w).2 X
    have h₁ : HasDerivAt (fun t : ℝ => (D w) (γ X (ofAdd t))) (D (X :: w) 1) 0 := by
      simpa only [D, comp_def, ContinuousMap.evalCLM_apply, compactLeftTranslate_apply, mul_one] using
        (ContinuousMap.evalCLM ℝ (1 : K)).hasFDerivAt.comp_hasDerivAt 0 h
    have h' := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    symm
    change B (D w (γ X (ofAdd t))) =
      compactLeftRegular ν (γ X (ofAdd t))⁻¹ (B (D w 1))
    rw [leftWord_eq_inverseOrbit (hp := hp) u hu horbit w]
    exact hB (γ X (ofAdd t))⁻¹ (D w 1)
  let f := R.coverCompactL2DerivativeRepresentative p ν hp [] U
  have hJ : ContinuousMap.toLp (E := W) 2 ν ℂ f = B (u 1) :=
    R.toLp_coverCompactL2DerivativeRepresentative p ν hp U hU []
  have hf := R.isSmoothAlong_coverCompactL2DerivativeRepresentative p ν hp U hU
  obtain ⟨v, hv⟩ := exists_inducedFamilyCompactToLp_eq_of_minimal p P hp hP τ ν f hf
    (hJ ▸ hcov (u 1))
  refine ⟨(e).symm v, heval (u 1) ((e).symm v) ?_⟩
  change inducedFamilyCompactToLp p P hp τ ν (e ((e).symm v)) = B (u 1)
  rw [(e).apply_symm_apply, hv, hJ]

variable {D : ParabolicPair R} (hD : D.splitPart = ⊥)

local notation "σ" => MonoidHom.comp π.action (Subgroup.subtype (D.coverM p))

set_option maxHeartbeats 850000 in
/-- For a full pair, the imaginary-exponent Frobenius map is surjective onto
smooth sections. -/
theorem surjective_frobeniusSmoothLift_of_imaginary (hM : D.coverM p = ⊤)
    (hη : η = P.hermitianDualExponent η) :
    Surjective (d.frobeniusSmoothLift ν μ hP hR hD) := by
  intro J₀
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  have hJ (g : E) : J₀.val g = π.action g⁻¹ (J₀.val 1) := by
    let m : D.coverM p := ⟨g, hM ▸ Subgroup.mem_top g⟩
    have h := J₀.property.2 1 m 0 1
    simp only [one_mul, D.coverA_zero p hp, mul_one, map_zero, Complex.ofReal_zero,
      add_zero, neg_zero, Complex.exp_zero, one_smul, Subgroup.coe_one] at h
    exact h
  let u := D.inducedSmoothTranslateCompact p J₀ 1
  have hu₀ (k : K) : u k = J₀.val k := by
    change J₀.val ((1 : E)⁻¹ * (k : E)) = J₀.val k
    rw [inv_one, one_mul]
  let v := coverInducedCompactRestrictionEquiv p D hp σ J₀
  have huv : (u : K → π.Space) = (inducedFamilyToCompactSmooth p hp D σ v).val := by
    funext k
    rw [hu₀, inducedFamilyToCompactSmooth_apply]
    rfl
  have hu : IsSmoothAlong γ u :=
    huv ▸ (inducedFamilyToCompactSmooth p hp D σ v).property.1
  have horbit (k : K) : u k = π.action (k : E)⁻¹ (u 1) := by
    rw [hu₀, hu₀, hJ]
    rfl
  obtain ⟨F, hF⟩ := d.exists_frobeniusSectionEvaluation_of_imaginary ν μ hP hR hη u hu horbit
  refine ⟨F, Subtype.ext (funext fun g => ?_)⟩
  rw [d.frobeniusSmoothLift_apply ν μ hP hR hD, hF, hu₀]
  exact (hJ g).symm

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
