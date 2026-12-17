import Langlands.Covering.KazhdanPatterson.KPTracePowerComparison

/-! # Local removal on normalized adelic tensors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula KTheory NumberField IsDedekindDomain
open kpTraceCentreCoordinates GlobalClassFieldTheory.Reciprocity JacquetLanglands BaseChange
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _

private theorem split_congr {Y P M : Type*} [Group Y] [TopologicalSpace Y] [Group P]
    [TopologicalSpace P] [MeasurableSpace P] [Group M] [TopologicalSpace M]
    (e : Y ≃ₜ* P × M) (α : Measure P) (c : ℂ) (k l : Y → ℂ) (x : M)
    (h : ∀ y, (e y).2 = x → k y = l y) :
    kpTraceNormalizedSplit e α c k x = kpTraceNormalizedSplit e α c l x := by
  apply integral_congr_ae
  filter_upwards with p
  rw [h _ (by rw [e.apply_symm_apply])]

section Tensor
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
variable {A : Type} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hr : r ≠ 0) (v : HeightOneSpectrum (𝓞 K))
local notation "w₀" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "B" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "π" => kpSplitCentreQuotientProjection D hr
local notation "E" => kpAdelicGLEval r w₀

/-- One finite factor is removed on the linear power and on the covering
projection. All other coordinates agree. -/
def kpTraceTensorCutAt (U : Set ((L) w₀)) (f : ∀ w : V, (L) w → ℂ)
    (u : ∀ w : V, B w → ℂ) (f' : ∀ w : V, (L) w → ℂ) (u' : ∀ w : V, B w → ℂ) : Prop :=
  (∀ w, w ≠ w₀ → f' w = f w ∧ u' w = u w) ∧
  (∀ g, f' w₀ g = if g ^ n ∈ U then 0 else f w₀ g) ∧
  ∀ y, u' w₀ y = if y.right ∈ U then 0 else u w₀ y

variable [∀ w, TopologicalSpace (D.localCocycle w).Extension]
  [∀ w, IsTopologicalGroup (D.localCocycle w).Extension]
  (hOpen : ∀ᶠ w in cofinite, IsOpen (D.liftedLevel w : Set (D.localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection (D.localCocycle w)))
  (hA : ∀ a : A, a ^ n = 1)
local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

/-- The normalized split averages agree off the removed locus and vanish on it. -/
theorem kpTraceTensorCutAt.assemble {ε : A →* ℂˣ} {f f' : ∀ w : V, (L) w → ℂ}
    {u u' : ∀ w : V, B w → ℂ} {U : Set ((L) w₀)}
    (h : kpTraceTensorCutAt D v U f u f' u') (hf : kpTraceTensorFactors D ε f u)
    (hf' : kpTraceTensorFactors D ε f' u') (α : Measure ℝ≥0ˣ) (b t : ℂ) :
    (∀ x : H, kpTraceAdelicLinearTest hr n α b f' x ≠ 0 →
      kpTraceAdelicLinearTest hr n α b f x ≠ 0 ∧ (E x.val) ^ n ∉ U) ∧
    ∀ x : M, kpTraceAdelicCoverTest D hOpen hπ hr hA α t u' x ≠ 0 →
      kpTraceAdelicCoverTest D hOpen hπ hr hA α t u x ≠ 0 ∧ E (π x).val ∉ U := by
  have hs := kpTraceTensorFactors.supportAt D hr v hOpen hπ hA hf' α b t
  constructor
  · intro x hx
    have hn : (E x.val) ^ n ∉ U := by
      intro hy
      exact hs.1 x hx (by rw [h.2.1, ite_eq_left hy])
    refine ⟨?_,hn⟩
    have he : kpTraceAdelicLinearTest hr n α b f' x = kpTraceAdelicLinearTest hr n α b f x := by
      apply split_congr
      intro y hxy
      obtain ⟨z,rfl⟩ := kpNumberFieldAdelicProjection_surjective D y
      rw [kpNumberFieldAdelicProjection_apply, linearTensor_apply, linearTensor_apply]
      apply finprod_congr
      intro w
      by_cases hw : w = w₀
      · subst w
        rw [h.2.1, ite_eq_right]
        rw [← hxy] at hn
        change (E (π (q z)).val) ^ n ∉ U at hn
        rw [kpSplitCentreQuotientProjection_eval_finite] at hn
        exact hn
      · rw [(h.1 w hw).1]
    exact he ▸ hx
  · intro x hx
    have hn : E (π x).val ∉ U := by
      obtain ⟨y,hy,hne⟩ := hs.2 x hx
      intro hy'
      exact hne (by rw [h.2.2, hy, ite_eq_left hy'])
    refine ⟨?_,hn⟩
    have he : kpTraceAdelicCoverTest D hOpen hπ hr hA α t u' x =
        kpTraceAdelicCoverTest D hOpen hπ hr hA α t u x := by
      apply split_congr
      intro y hxy
      obtain ⟨z,rfl⟩ := D.coverMap_surjective y
      rw [hf'.2.2.2.1.restrictedTensor_coverMap, hf.2.2.2.1.restrictedTensor_coverMap]
      apply finprod_congr
      intro w
      by_cases hw : w = w₀
      · subst w
        rw [h.2.2, ite_eq_right]
        rw [← hxy, kpTraceCoverSplit_apply] at hn
        change E (π (q (D.coverMap z))).val ∉ U at hn
        rw [kpSplitCentreQuotientProjection_eval_finite] at hn
        exact hn
      · rw [(h.1 w hw).2]
    exact he ▸ hx
end Tensor

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
set_option maxRecDepth 3500
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)
local notation "R" => kpTraceNormOneEmbedding K (r+1)

/-- A single removal set works for both adelic tensors and for every realization
of the indicated local replacement. Compact support is required before the cut. -/
def TensorRemovalStatement : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  ∀ (v w : Global.FinitePlace K) (x : C.Component v) (α : Measure ℝ≥0ˣ) (b t : ℂ)
    (f : ∀ i : V, (L) i → ℂ) (u : ∀ i : V, B i → ℂ),
    kpTraceTensorFactors D C.ε.val f u →
    (∀ g, f (.inl w) g ≠ 0 → IsRegularSemisimple (g ^ n)) →
    (∀ y, u (.inl w) y ≠ 0 → IsRegularSemisimple y.right) →
    let F := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let Y := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    HasCompactSupport F → HasCompactSupport Y →
    ∃ U : Set (C.tracePlace x).Lin, (C.tracePlace x).Removal U ∧
      ∀ f' u', kpTraceTensorCutAt D v U f u f' u' → kpTraceTensorFactors D C.ε.val f' u' →
        kpTracePowerSupport R n (kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f') ∧
        kpTracePowerSupport ((q).comp σ) 1 (kpTraceAdelicCoverTest D C.levels C.proj
          (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property) α t u')

theorem tensorRemoval : C.TensorRemovalStatement := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro v w x α b t f u h hw hw' F Y hF hY
  have hr := Nat.succ_ne_zero r
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
  have hs := kpTraceTensorFactors.supportAt D hr w C.levels C.proj
    (fun a => Subtype.ext a.property) h α b t
  obtain ⟨U,hU,hpair⟩ := kpTracePowerSupport_pair K r n c hζ C v x w M P hq.continuous
    hq.surjective ((q).comp σ) (kpSplitCentreQuotientProjection_rational D σ hσ hr) F Y hF hY
    (fun g hg => hw _ (hs.1 g hg)) (fun g hg => by
      obtain ⟨y,hy,hu⟩ := hs.2 g hg
      rw [← hy]
      exact hw' y hu)
  refine ⟨U,hU,?_⟩
  intro f' u' hcut h'
  obtain ⟨hl,hc⟩ := kpTraceTensorCutAt.assemble D hr v C.levels C.proj
    (fun a => Subtype.ext a.property) hcut h h' α b t
  exact hpair _ _ hl hc

end KPTraceCoverData
end Langlands.KazhdanPatterson
