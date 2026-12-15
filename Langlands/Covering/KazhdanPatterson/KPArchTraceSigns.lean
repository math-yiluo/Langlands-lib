import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceSymbol
import Langlands.Covering.KazhdanPatterson.KPTraceStarReciprocity

/-! # A reciprocal trace formula for the rank-two star signs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open KTheory JacquetLanglands BaseChange NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
  (he : Even n) (x : GeneralLinear 2 K)

omit [NumberField K] in
include he in
theorem kpTrace_ne_zero_of_regular_even [CharZero K] (hx : IsRegularSemisimple (x ^ n)) :
    x.val.trace ≠ 0 := by
  simpa only [kpRootSumDiscriminant_fin_two] using (kpStarSignNonvanishing (NeZero.ne n) he x hx).1

/-- The reciprocal family of rank-two signs given by the negative determinant and trace. -/
def kpRankTwoTraceSigns (ht : x.val.trace ≠ 0) (v : NumberFieldPlace K) : rootsOfUnity n K :=
  kpSignRootOfUnity he (kpTraceQuadraticSign (-x.det) (Units.mk0 x.val.trace ht) v)

set_option maxHeartbeats 800000 in
theorem kpRankTwoTraceSigns_finitePlace (hx : IsRegularSemisimple (x ^ n))
    (ht : x.val.trace ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    kpRankTwoTraceSigns he x ht (.inl v) = kpTraceFiniteSign v n x := by
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let g := baseChange K F 2 x
  have hr : IsRegularSemisimple (g ^ n) := by
    unfold g
    rw [← map_pow]
    exact isRegularSemisimple_baseChange hx
  have htr : g.val.trace ≠ 0 := kpTrace_ne_zero_of_regular_even he g hr
  rw [kpRankTwoTraceSigns, kpTraceQuadraticSign_inl, kpTraceFiniteSign, dite_eq_left he,
    kpRankTwoTraceSign (NeZero.ne n) he g hr, kpQuadraticEntrySign,
    dite_eq_left ⟨neg_ne_zero.mpr g.det_ne_zero, htr⟩]
  congr 2
  · apply congrArg
    apply Units.ext
    change algebraMap K F (-x.val.det) = -(x.val.map (algebraMap K F)).det
    rw [map_neg, RingHom.map_det]
    rfl
  · apply Units.ext
    exact AddMonoidHom.map_trace (algebraMap K F) x.val

theorem kpRankTwoTraceSigns_starFamily (hx : IsRegularSemisimple (x ^ n)) (ht : x.val.trace ≠ 0) :
    kpTraceStarFamily C x (kpRankTwoTraceSigns he x ht) := by
  have hf := kpTraceQuadraticSign_finite (-x.det) (Units.mk0 x.val.trace ht)
  apply kpTrace_exists_star_family
  · refine hf.subset ?_
    intro v hv h
    exact hv (by rw [kpRankTwoTraceSigns, h, map_one])
  · unfold kpRankTwoTraceSigns
    rw [← MonoidHom.map_finprod _ hf, kpTraceQuadraticSign_product, map_one]
  · exact kpRankTwoTraceSigns_finitePlace he x hx ht

open private quadratic_complex from Langlands.Covering.KazhdanPatterson.KPTraceStarReciprocity

omit [NeZero n] in
theorem kpRankTwoTraceSigns_complex (ht : x.val.trace ≠ 0) {v : InfinitePlace K} (hv : v.IsComplex) :
    kpRankTwoTraceSigns he x ht (.inr v) = 1 := by
  rw [kpRankTwoTraceSigns, quadratic_complex _ _ hv, map_one]

open private signEquiv from Langlands.Covering.KazhdanPatterson.KPTraceQuadraticProduct

theorem kpRankTwoTraceSigns_two (h₂ : (primitiveRoots 2 K).Nonempty) (ht : x.val.trace ≠ 0)
    (v : NumberFieldPlace K) :
    kpRankTwoTraceSigns (by decide : Even 2) x ht v = placeSteinbergSymbol h₂ v
      (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom (-x.det))
      (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom (Units.mk0 x.val.trace ht)) := by
  exact (signEquiv K).apply_symm_apply _

end Langlands.KazhdanPatterson
