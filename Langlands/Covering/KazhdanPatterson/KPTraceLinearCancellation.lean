import Langlands.Covering.KazhdanPatterson.KPTraceScalarSum

/-! # Cancellation of the linear terms with nonregular powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open JacquetLanglands Langlands.BaseChange
open private scalar_sum from Langlands.Covering.KazhdanPatterson.KPTraceScalarSum

variable {K : Type} [Field K] {n r : ℕ}
local notation "C" => ConjClasses (GeneralLinear r K)
local notation "S" => Set.range (kpTraceRootIndex (K := K) (n := n) (r := r))

theorem kpTraceLinearOrbit_eq_iff (X Y : C) :
    kpTraceLinearOrbit Y = kpTraceLinearOrbit X ↔ Y ∈ kpTraceLinearOrbit X := by
  constructor
  · intro h
    rw [← h]
    exact ⟨1, kpTraceClassTranslate_one _⟩
  · rintro ⟨a, rfl⟩
    ext Z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b * a, kpTraceClassTranslate_mul _ _ _⟩
    · rintro ⟨b, rfl⟩
      refine ⟨b * a⁻¹, ?_⟩
      dsimp only
      rw [← kpTraceClassTranslate_mul, inv_mul_cancel_right]

/-- Retain the classes represented by roots of regular elliptic powers. -/
def kpTraceRegularPart (n : ℕ) (v : C → ℂ) : C → ℂ :=
  (Set.range (kpTraceRootIndex (K := K) (n := n) (r := r))).indicator v

variable [CharZero K]
theorem kpTraceRootIndex_translate {X : C} (h : X ∈ S) (a : Kˣ) : kpTraceClassTranslate a X ∈ S := by
  obtain ⟨⟨Y, D⟩, rfl⟩ := h
  obtain ⟨x, hx, _, he⟩ := kpTraceRoots.exists_rep Y D
  change kpTraceClassTranslate a D.val ∈ S
  rw [← hx, kpTraceClassTranslate_mk]
  apply kpTraceRootIndex_mem
  have hc : Commute (scalar a) x := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [hc.mul_pow, ← map_pow]
  exact isRegularElliptic_center_mul he (GeneralLinear.scalarToCenter (a ^ n))


theorem kpTraceRegularPart_scalarSum (v : C → ℂ) (x : GeneralLinear r K)
    (hx : IsRegularElliptic (x ^ n)) :
    kpTraceLinearScalarSum (kpTraceRegularPart n v) x = kpTraceLinearScalarSum v x := by
  apply tsum_congr
  intro a
  exact Set.indicator_of_mem (kpTraceRootIndex_translate (kpTraceRootIndex_mem x hx) a) v

/-- It suffices that the sum over scalars vanish on every exceptional orbit. -/
theorem kpTraceRegularPart_tsum (hr : 0 < r) (v : C → ℂ) (hv : Summable v)
    (hs : ∀ X ∈ Function.support v, ∃ x : GeneralLinear r K, ConjClasses.mk x = X ∧ IsRegularElliptic x)
    (hz : ∀ x : GeneralLinear r K, IsRegularElliptic x → ¬ IsRegularElliptic (x ^ n) →
      kpTraceLinearScalarSum v x = 0) :
    ∑' X, kpTraceRegularPart n v X = ∑' X, v X := by
  have ht : Summable (kpTraceRegularPart n v) := hv.indicator _
  rw [← (ht.hasSum.tsum_fiberwise kpTraceLinearOrbit).tsum_eq,
    ← (hv.hasSum.tsum_fiberwise kpTraceLinearOrbit).tsum_eq]
  apply tsum_congr
  intro s
  by_cases h : ∃ X ∈ S, kpTraceLinearOrbit X = s
  · obtain ⟨X, hX, rfl⟩ := h
    apply tsum_congr
    intro Y
    obtain ⟨a, ha⟩ := (kpTraceLinearOrbit_eq_iff X Y.val).mp Y.property
    exact Set.indicator_of_mem (ha ▸ kpTraceRootIndex_translate hX a) v
  · have hnot (Y : kpTraceLinearOrbit ⁻¹' {s}) : Y.val ∉ S := fun hy => h ⟨_, hy, Y.property⟩
    have he (Y : kpTraceLinearOrbit ⁻¹' {s}) : kpTraceRegularPart n v Y.val = 0 :=
      Set.indicator_of_notMem (hnot Y) v
    simp only [he, tsum_zero]
    by_cases hn : ∃ Y : kpTraceLinearOrbit ⁻¹' {s}, v Y.val ≠ 0
    · obtain ⟨Y, hY⟩ := hn
      obtain ⟨x, hx, he⟩ := hs Y.val hY
      have hx' : ¬ IsRegularElliptic (x ^ n) := fun hreg => hnot Y (hx ▸ kpTraceRootIndex_mem x hreg)
      have hs' : kpTraceLinearOrbit (ConjClasses.mk x) = s := by rw [hx]; exact Y.property
      have hp := kpTrace_stabilizer_card_pos x hr
      have heq := (scalar_sum kpTraceClassTranslate (ConjClasses.mk x)
        (fun a b => kpTraceClassTranslate_mul a b _) kpTraceClassTranslate_injective kpTraceLinearOrbit s
        (by rw [← hs']; exact kpTraceLinearOrbit_eq_iff _) v hv hp).2
      exact ((mul_eq_zero.mp (heq.symm.trans (hz x he hx'))).resolve_left (Nat.cast_ne_zero.mpr hp.ne')).symm
    · push Not at hn
      simp only [hn, tsum_zero]

/-- Compare the two series allowing exceptional linear classes, provided their
whole scalar sums vanish. -/
theorem kpTrace_geometric_sum_of_cancellation [NeZero n] {c : ℤ}
    (hζ : (primitiveRoots n K).Nonempty) (hr : 0 < r) (v u : C → ℂ)
    (hv : Summable v) (hu : Summable u)
    (hs : ∀ X ∈ Function.support v, ∃ x : GeneralLinear r K, ConjClasses.mk x = X ∧ IsRegularElliptic x)
    (ht : Function.support u ⊆ Set.range (kpTraceClassOfParameter (K := K) (n := n) (r := r) (c := c)))
    (hz : ∀ x : GeneralLinear r K, IsRegularElliptic x → ¬ IsRegularElliptic (x ^ n) →
      kpTraceLinearScalarSum v x = 0)
    (hm : ∀ x : GeneralLinear r K, IsRegularElliptic (x ^ n) →
      kpTraceCoverScalarSum n c u x = kpTraceLinearScalarSum v x) :
    ∑' i, u i = ∑' i, v i := by
  refine Eq.trans ?_ (kpTraceRegularPart_tsum hr v hv hs hz)
  refine kpTrace_geometric_sum_of_scalar_sums (c := c) hζ hr _ u (hv.indicator _) hu ?_ ht ?_
  · intro X hX
    by_contra hn
    exact hX (Set.indicator_of_notMem hn _)
  · intro x hx
    exact (hm x hx).trans (kpTraceRegularPart_scalarSum v x hx).symm

end Langlands.KazhdanPatterson
