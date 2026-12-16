import Langlands.Covering.KazhdanPatterson.KPSectionSplitOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor
import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit

/-! # Restricted tensors on translated rational orbits -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
open private scalarSection determinantNorm_scalarSection mem_splitCentre_iff_scalarSection
  from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open private eval_scalarSection from Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "P" => kpTraceCoverSplit D C.levels C.proj
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings w)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
local notation "τ" => (D).localCocycle

/-- The local coordinate of the positive scalar of prescribed determinant norm. -/
def kpSectionScalar (r : ℕ) (w : V) (t : ℝ≥0ˣ) : GeneralLinear r (KTheory.placeCompletion K w) :=
  kpAdelicGLEval r w (scalarSection t)

theorem kpSectionScalar_finite (r : ℕ) (v : FinitePlace K) (t : ℝ≥0ˣ) :
    kpSectionScalar r (.inl v) t = 1 := eval_scalarSection v t

/-- Translate a local linear test by the local coordinate of the split scalar. -/
def kpSectionLinearSlice (w : V) (t : ℝ≥0ˣ) (f : (L) w → ℂ) (g : (L) w) : ℂ :=
  f (kpSectionScalar r w t * g)

/-- Translate a local cover test by the power lift of the local split scalar. -/
def kpSectionCoverSlice (w : V) (t : ℝ≥0ˣ) (u : (τ w).Extension → ℂ) (g : (τ w).Extension) : ℂ :=
  u (kpNthPowerLift (τ w) n (kpSectionScalar r w t) * g)

theorem kpSectionLinearSlice_finite (v : FinitePlace K) (t : ℝ≥0ˣ) (f : (L) (.inl v) → ℂ) :
    kpSectionLinearSlice (.inl v) t f = f := by
  funext g
  rw [kpSectionLinearSlice, kpSectionScalar_finite, one_mul]

theorem kpSectionCoverSlice_finite (v : FinitePlace K) (t : ℝ≥0ˣ)
    (u : (τ (.inl v)).Extension → ℂ) : kpSectionCoverSlice C (.inl v) t u = u := by
  have h := pow_eq_kpNthPowerLift (τ (.inl v)) hA 1
  rw [map_one, one_pow] at h
  funext g
  rw [kpSectionCoverSlice, kpSectionScalar_finite, ← h, one_mul]

variable (S : Finset (FinitePlace K)) (hr : r ≠ 0)
local notation "T" => kpSelectedCoverPlaces S

variable (n) in
/-- The orbit of a translated linear tensor has the ordinary integrality tail. -/
theorem kpSection_linear_slice_product (x : X) (t : ℝ≥0ˣ) (f : ∀ w : V, (L) w → ℂ)
    (hf : ∀ w ∉ T, ∀ b, f w b = if b ∈ (I) w then 1 else 0) (a : G) :
    twistedOrbitFunction (MonoidHom.id _) (R x)
      (fun g => linearTensor Q f (kpTraceNormSplit hr (t, g)))
      (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
    (∏ w ∈ T, twistedOrbitFunction (MonoidHom.id _) ((B) w x)
      (kpSectionLinearSlice w t (f w)) (Quotient.mk _ (E w a))) *
        kpTraceTailIndicator S (a⁻¹ * (R x).val * a) := by
  have hn : (kpTraceNormSplit hr).symm (R x).val = (1, R x) := by
    rw [← kpTraceNormSplit_one hr (R x)]
    exact (kpTraceNormSplit hr).symm_apply_apply _
  have he : kpTraceNormSplit hr (t,
      ((kpTraceNormSplit hr).symm a).2⁻¹ * R x * ((kpTraceNormSplit hr).symm a).2) =
      scalarSection t * (a⁻¹ * (R x).val * a) := by
    apply (kpTraceNormSplit hr).symm.injective
    have hs : (kpTraceNormSplit (K := K) hr).symm (scalarSection t) = (t, 1) := by
      apply (kpTraceNormSplit hr).symm_apply_eq.mpr
      change scalarSection t = scalarSection t * (1 : H).val
      rw [Subgroup.coe_one, mul_one]
    rw [ContinuousMulEquiv.symm_apply_apply, map_mul, map_mul, map_mul, map_inv, hn, hs]
    apply Prod.ext <;> simp
  rw [twistedOrbitFunction_mk, MonoidHom.id_apply, he, linearTensor]
  simp_rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply]
  rw [kpTraceTailProduct_eq S (a⁻¹ * (R x).val * a) _]
  · congr 1
    apply Finset.prod_congr rfl
    intro w _
    change f w (E w (scalarSection t * (a⁻¹ * AdelicGL.rational K r x * a))) = _
    rw [map_mul, map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
    rfl
  · rintro (v | v) hw
    · rw [map_mul, eval_scalarSection, one_mul, hf _ hw]
    · exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

set_option maxHeartbeats 1200000 in
/-- The power of a lift of the scalar supplies the split coordinate on the cover. -/
theorem kpSection_cover_slice_eval (t : ℝ≥0ˣ) (y : (D).RestrictedLocalCovers)
    (hy : determinantNorm K r (p ((D).coverMap y)) = 1)
    {u : ∀ w : V, (τ w).Extension → ℂ} (hu : (D).IsGenuineLocalFactors C.ε.val⁻¹ u) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    (D).restrictedTensor u ((P hr hA).symm (t ^ n, q ((D).coverMap y))) =
      ∏ᶠ w, kpSectionCoverSlice C w t (u w) (y w) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨s, hs⟩ := kpNumberFieldAdelicProjection_surjective D (scalarSection t)
  obtain ⟨l, rfl⟩ := (D).coverMap_surjective s
  have hl : q ((D).coverMap l ^ n) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    refine Subgroup.subset_closure ⟨(D).coverMap l, ?_, rfl⟩
    rw [hs, mem_splitCentre_iff_scalarSection hr, determinantNorm_scalarSection hr]
  have he : (P hr hA).symm (t ^ n, q ((D).coverMap y)) = (D).coverMap (l ^ n * y) := by
    apply (P hr hA).symm_apply_eq.mpr
    rw [kpTraceCoverSplit_apply, map_mul, map_pow, map_mul, map_pow, hs, map_mul, map_pow,
      determinantNorm_scalarSection hr, hy, map_mul, hl, one_mul, mul_one]
  rw [he, hu.restrictedTensor_coverMap]
  apply finprod_congr
  intro w
  change u w ((l w) ^ n * y w) = _
  have hlw : projection (τ w) (l w) = kpSectionScalar r w t := by
    change (l w).right = _
    rw [← kpAdelicGLEval_projection_coverMap D, hs]
    rfl
  rw [pow_eq_kpNthPowerLift _ hA, hlw]
  rfl

set_option maxHeartbeats 1600000 in
/-- The translated projected orbit has the same integrality tail as the root orbit. -/
theorem kpSection_cover_slice_product {x : X} (hx : IsRegularSemisimple (x ^ n)) (t : ℝ≥0ˣ)
    (z : (D).RestrictedLocalCovers) (hz : (D).coverMap z = σ (x ^ n))
    (ht : kpTraceTailAgreement D S C.ε.val x z)
    {u : ∀ w : V, (τ w).Extension → ℂ} (hg : (D).IsGenuineLocalFactors C.ε.val⁻¹ u)
    (hu : ∀ w ∉ T, u w = kpTraceTailUnit D C.ε.val w) (a : G) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx)
      (fun m => (D).restrictedTensor u ((P hr hA).symm (t ^ n, m)))
      (Quotient.mk _ ((kpTraceNormSplit hr).symm a).2) =
    (∏ w ∈ T, kpTraceCoverOrbit (τ w) ((B) w x) (z w) (kpSectionCoverSlice C w t (u w))
      (Quotient.mk _ (E w a))) * kpTraceTailIndicator S (a⁻¹ * (R x).val * a) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  obtain ⟨y,hy⟩ := kpNumberFieldAdelicProjection_surjective D a
  obtain ⟨g,rfl⟩ := (D).coverMap_surjective y
  have he : ((kpTraceNormSplit hr).symm a).2 = kpSplitCentreQuotientProjection D hr (q ((D).coverMap g)) := by
    rw [← hy]; rfl
  have hn : determinantNorm K r (p ((D).coverMap (g⁻¹ * z * g))) = 1 := by
    simp only [map_mul, map_inv, hz, hσ, determinantNorm_rational, mul_one, inv_mul_cancel]
  rw [he]
  refine (kpTraceProjectedOrbit_mk D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx)
    _ (q ((D).coverMap g))).trans ?_
  rw [map_one, one_mul, ← hz, ← map_inv, ← map_mul, ← map_mul,
    ← map_inv, ← map_mul, ← map_mul, kpSection_cover_slice_eval C hr t _ hn hg]
  rw [kpTraceTailAgreement.product D S ht g a hy _]
  · congr 1
    apply Finset.prod_congr rfl
    intro w _
    have hp : projection (τ w) (z w) = ((B) w x) ^ n := by
      change (z w).right = _
      rw [← kpAdelicGLEval_projection_coverMap D, hz, hσ, kpAdelicGLEval_rational, ← map_pow]
      rfl
    rw [← hy, kpAdelicGLEval_projection_coverMap]
    exact (kpTraceCoverOrbit_mk _ hA hp (kpSectionCoverSlice C w t (u w)) (g w)).symm
  · rintro (v | v) hw
    · rw [kpSectionCoverSlice_finite, hu _ hw]
      rfl
    · exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

end Langlands.KazhdanPatterson
