import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositivePaired
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFibreRelation

/-! # Opposite multiples of one restricted character -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson
open HarmonicAnalysis
open scoped Classical
variable {I G H : Type} [TopologicalSpace G] [TopologicalSpace H]
    {U : Set G} {L : Set H} {p : Distribution G} {q : Distribution H}
    {χ : I → Distribution G} {ψ : I → Distribution H} {B W D : Set I}

private theorem sum_repetitions {S : Set I} (hf : S.Finite) {f : I → ℂ} {x : ℂ}
    (he : ∀ i ∈ S, f i = x) : HasSum (S.indicator f) (hf.toFinset.card * x) := by
  have h : HasSum (S.indicator f) (∑ i ∈ hf.toFinset, S.indicator f i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => Set.indicator_of_notMem (by simpa using hi) _
  rwa [Finset.sum_congr rfl (g := fun _ => x) (fun i hi =>
    (Set.indicator_of_mem (hf.mem_toFinset.mp hi) _).trans (he i (hf.mem_toFinset.mp hi))),
    Finset.sum_const,nsmul_eq_mul] at h

/-- The second distribution restricts to a positive rational multiple
of the first, which is detected on the locus. -/
def HasKPPositiveRationalRay (L : Set H) (q ψ : Distribution H) : Prop :=
  (∃ t : SchwartzBruhat H, Function.support t ⊆ L ∧ q t ≠ 0) ∧
  ∃ c : ℚ, 0 < c ∧ ∀ t : SchwartzBruhat H, Function.support t ⊆ L → ψ t = (c : ℂ) * q t

/-- If all the single exceptions on the second side have the same character,
its restriction is a positive rational multiple of the target. -/
theorem HasKPPositivePairedTrace.single_ray {i j : I}
    (h : HasKPPositivePairedTrace U L (χ i) q χ ψ B W D) (hu : HasKPIntegralSpan U χ)
    (hj : j ∈ W) (he : ∀ k ∈ W, ψ k = ψ j) :
    W.Finite ∧ HasKPPositiveRationalRay L q (ψ j) := by
  obtain ⟨c,hc,hs⟩ := h.rational_scalar hu
  obtain ⟨φ,⟨⟨t,ht,hq⟩,_⟩,hf⟩ := h.1.1
  have hn : ψ j t ≠ 0 := by
    intro hz
    have hzero : W.indicator (fun k => ψ k t) = 0 := by
      funext k
      by_cases hk : k ∈ W
      · simp [hk,he k hk,hz]
      simp [hk]
    have hsum := hs.2.1 t ht
    rw [hzero] at hsum
    exact mul_ne_zero (by exact_mod_cast hc.ne') hq (hsum.unique hasSum_zero)
  have hW : W.Finite := (hf t).1.subset fun k hk => by
    simpa [Function.mem_support,hk,he k hk] using hn
  have hm : 0 < hW.toFinset.card := Finset.card_pos.mpr ⟨j,hW.mem_toFinset.mpr hj⟩
  refine ⟨hW,⟨t,ht,hq⟩,c / hW.toFinset.card,by positivity,?_⟩
  intro u hu'
  have heq := (hs.2.1 u hu').unique (sum_repetitions hW (x := ψ j u) fun k hk => by rw [he k hk])
  rw [Rat.cast_div,Rat.cast_natCast,div_mul_eq_mul_div,heq]
  exact (mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne' : (hW.toFinset.card : ℂ) ≠ 0)).symm

/-- Retain the double exceptions with one fixed opposite character. Their
visible characters give an integral relation on the restricted tests, with
local finiteness even on unrestricted tests. -/
theorem HasKPPairedTrace.integral_in_class
    (h : HasKPPairedTrace U L p q χ ψ B W D) (hs : HasKPTraceSeparation ψ)
    {j : I} (hj : j ∈ W) {t : SchwartzBruhat H} (ht : Function.support t ⊆ L) (hn : ψ j t ≠ 0)
    {A : Set (Distribution G)} (ha : ∀ k ∈ D, ψ k = ψ j →
      (∃ y : SchwartzBruhat G, Function.support y ⊆ U ∧ χ k y ≠ 0) → χ k ∈ A) :
    HasKPIntegralRelation U p A := by
  obtain ⟨φ,_,hf⟩ := h.1
  let S := {k ∈ W | ψ k = ψ j}
  let J := {k ∈ D | ψ k = ψ j ∧ ∃ y : SchwartzBruhat G, Function.support y ⊆ U ∧ χ k y ≠ 0}
  have hS : S.Finite := (hf t).1.subset fun k hk => by
    simpa [Function.mem_support,hk.1,hk.2] using hn
  refine ⟨hS.toFinset.card,Finset.card_pos.mpr ⟨j,hS.mem_toFinset.mpr ⟨hj,rfl⟩⟩,
    J,fun k => χ k.val,fun k => ha k.val k.property.1 k.property.2.1 k.property.2.2,?_,?_⟩
  · intro y
    obtain ⟨_,_,hr⟩ := h.2
    have hd := ((hr y).2.2 t ht).1
    refine (hd.preimage (f := (Subtype.val : J → I)) Subtype.val_injective.injOn).subset ?_
    intro k hk
    change χ k.val y ≠ 0 at hk
    simpa [Function.mem_support,k.property.1,k.property.2.1] using mul_ne_zero hn hk
  intro y hy
  let T := W ∪ {k ∈ D | χ k y ≠ 0}
  have hfin (u : SchwartzBruhat H) : {k ∈ T | ψ k u ≠ 0}.Finite := by
    obtain ⟨hw,_,hd⟩ := hf u
    refine (hw.union (hd y hy).1).subset ?_
    rintro k ⟨hk,hne⟩
    rcases hk with hk | ⟨hk,hn'⟩
    · exact Or.inl (by simpa [Function.mem_support,hk] using hne)
    exact Or.inr (by simpa [Function.mem_support,hk] using mul_ne_zero hn' hne)
  obtain ⟨u,hu⟩ := hs T hfin j (by intro h0; simp [h0] at hn)
  have hw : W.indicator (fun k => ψ k u) = S.indicator (fun _ => 1) := by
    funext k
    by_cases hk : k ∈ W
    · simp [S,hk,hu k (Or.inl hk),Set.indicator]
    simp [S,hk,Set.indicator]
  have hφ := (hf u).2.1
  rw [hw] at hφ
  have hv := hφ.unique (sum_repetitions hS (x := 1) (fun _ _ => rfl))
  rw [mul_one] at hv
  have hd := ((hf u).2.2 y hy).2
  rw [hv,mul_comm] at hd
  apply (hasSum_subtype_iff_indicator (s := J) (f := fun k => χ k y)).mpr
  refine hd.congr_fun fun k => ?_
  by_cases hk : k ∈ D
  · rw [Set.indicator_of_mem hk]
    by_cases hz : χ k y = 0
    · by_cases hjk : k ∈ J <;> simp [hjk,hz]
    rw [hu k (Or.inr ⟨hk,hz⟩)]
    by_cases he : ψ k = ψ j
    · have hjk : k ∈ J := ⟨hk,he,y,hy,hz⟩
      rw [Set.indicator_of_mem hjk,ite_eq_left he,mul_one]
    have hjk : k ∉ J := fun h => he h.2.1
    rw [Set.indicator_of_notMem hjk,ite_eq_right he,mul_zero]
  rw [Set.indicator_of_notMem hk,Set.indicator_of_notMem (show k ∉ J from fun h => hk h.1)]

end Langlands.KazhdanPatterson
