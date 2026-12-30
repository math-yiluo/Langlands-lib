import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic

/-! # Packing translates in a Cartan cover -/

open MeasureTheory
open scoped Pointwise
namespace Langlands.Endoscopy.LieKernel.CartanTruncation

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- A compact set is covered by finitely many cosets of an open subgroup. -/
private theorem translates {K : Subgroup Γ} (ho : IsOpen (K : Set Γ))
    {C : Set Γ} (hc : IsCompact C) :
    ∃ s : Finset Γ, ∀ x ∈ C, ∃ r ∈ s, r⁻¹ * x ∈ K := by
  refine hc.elim_finite_subcover (fun r => {x | r⁻¹ * x ∈ K})
    (fun r => ho.preimage (continuous_const.mul continuous_id)) ?_ |>.imp fun s hs x hx => ?_
  · intro x hx
    exact Set.mem_iUnion.mpr ⟨x, show x⁻¹ * x ∈ K by simp⟩
  · obtain ⟨r, hr, h⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨r, hr, h⟩

/-- Enlarging a finite set on both sides by fixed compact sets costs a fixed
factor in the number of double cosets. -/
theorem enlarge {K : Subgroup Γ} (ho : IsOpen (K : Set Γ))
    {C D : Set Γ} (hc : IsCompact C) (hd : IsCompact D) :
    ∃ B : ℕ, ∀ s : Finset Γ, ∃ f : Finset Γ, f.card ≤ B * s.card ∧
      ∀ x ∈ C, ∀ y ∈ D, ∀ r ∈ s, ∃ g ∈ f, x * r * y ∈ DoubleCoset.doubleCoset g K K := by
  classical
  obtain ⟨l, hl⟩ := translates ho hc.inv
  obtain ⟨m, hm⟩ := translates ho hd
  refine ⟨l.card * m.card, fun s => ?_⟩
  let f := fun p : (Γ × Γ) × Γ => p.1.1⁻¹ * p.2 * p.1.2
  refine ⟨((l ×ˢ m) ×ˢ s).image f, Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx y hy r hr
  obtain ⟨a, ha, ha'⟩ := hl x⁻¹ (Set.inv_mem_inv.mpr hx)
  obtain ⟨b, hb, hb'⟩ := hm y hy
  refine ⟨f ((a,b),r), Finset.mem_image_of_mem _
    (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hr⟩),
    DoubleCoset.mem_doubleCoset.mpr ⟨_, K.inv_mem ha', _, hb', ?_⟩⟩
  dsimp [f]
  group

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- When distinct lattice elements give distinct double cosets, extract
all the lattice elements meeting a finite family of double cosets. -/
theorem extract {L : Type*} [Nonempty L] (a : L → Γ) (K : Subgroup Γ)
    (hsep : ∀ x y, a x ∈ DoubleCoset.doubleCoset (a y) K K → x = y)
    (s : Finset Γ) :
    ∃ f : Finset L, f.card ≤ s.card ∧ ∀ x, ∀ g ∈ s, a x ∈ DoubleCoset.doubleCoset g K K →
      x ∈ f := by
  classical
  have aux (g : Γ) : ∃ y, ∀ x, a x ∈ DoubleCoset.doubleCoset g K K → x = y := by
    by_cases h : ∃ y, a y ∈ DoubleCoset.doubleCoset g K K
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun x hx => hsep x y (by rwa [DoubleCoset.doubleCoset_eq_of_mem hy])⟩
    · exact ⟨Classical.arbitrary L, fun x hx => (h ⟨x, hx⟩).elim⟩
  choose f hf using aux
  exact ⟨s.image f, Finset.card_image_le, fun x g hg hx =>
    Finset.mem_image.mpr ⟨g, hg, (hf g x hx).symm⟩⟩

section Pack

variable [MeasurableSpace Γ] [BorelSpace Γ]

/-- Cover a compact set by distinct left cosets. If their union is contained
in a second compact set, its measure bounds the size of the cover. -/
theorem pack (dt : Measure Γ) [dt.IsHaarMeasure] {J : Subgroup Γ}
    (ho : IsOpen (J : Set Γ)) (hc : IsCompact (J : Set Γ))
    {C D : Set Γ} (hC : IsCompact C) (hD : IsCompact D)
    (hsub : ∀ t ∈ C, ∀ j ∈ J, t * j ∈ D) :
    ∃ s : Finset Γ, s.card * dt.real (J : Set Γ) ≤ dt.real D ∧
      ∀ t ∈ C, ∃ r ∈ s, r⁻¹ * t ∈ J := by
  classical
  let F := fun r : Γ => {x | r⁻¹ * x ∈ J}
  have hopen (r) : IsOpen (F r) := ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun r : C => F r.val) (fun r => hopen _) (by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, show t⁻¹ * t ∈ J by simp⟩)
  let A := s.image fun r => F r.val
  have rep (U) (hU : U ∈ A) : ∃ t ∈ C, F t = U := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨t, t.property, rfl⟩
  choose! b hb hb' using rep
  have hvol (U) (hU : U ∈ A) : dt U = dt J := by
    rw [← hb' U hU]
    exact measure_preimage_mul dt _ _
  have hdis : Set.PairwiseDisjoint (A : Set (Set Γ)) id := by
    intro U hU V hV hne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    apply hne
    change t ∈ U at ht
    change t ∈ V at ht'
    rw [← hb' U hU] at ht ⊢
    rw [← hb' V hV] at ht' ⊢
    have eq (r : Γ) (h : t ∈ F r) : F r = F t := by
      ext x
      change r⁻¹ * x ∈ J ↔ t⁻¹ * x ∈ J
      have e : r⁻¹ * t * (t⁻¹ * x) ∈ J ↔ t⁻¹ * x ∈ J := J.mul_mem_cancel_left h
      simpa [mul_assoc] using e
    exact (eq _ ht).trans (eq _ ht').symm
  have hle : dt.real (⋃ U ∈ A, id U) ≤ dt.real D := by
    apply measureReal_mono _ hD.measure_lt_top.ne
    intro t ht
    obtain ⟨U, hU, ht⟩ := Set.mem_iUnion₂.mp ht
    change t ∈ U at ht
    rw [← hb' _ hU] at ht
    simpa using hsub _ (hb U hU) _ (show (b U)⁻¹ * t ∈ J from ht)
  rw [measureReal_biUnion_finset hdis (fun U hU => by
    rw [id_eq, ← hb' U hU]
    exact (hopen (b U)).measurableSet)
    (fun U hU => by simpa only [id_eq, hvol U hU] using (hc.measure_lt_top (μ := dt)).ne)] at hle
  refine ⟨A.image b, ?_, fun t ht => ?_⟩
  · refine le_trans ?_ hle
    calc
      _ ≤ (A.card : ℝ) * dt.real (J : Set Γ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) measureReal_nonneg
      _ = _ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun U hU => congrArg ENNReal.toReal (hvol U hU).symm
  · obtain ⟨r, hr, ht⟩ := Set.mem_iUnion₂.mp (hs ht)
    have hr' : F r.val ∈ A := Finset.mem_image_of_mem _ hr
    refine ⟨_, Finset.mem_image_of_mem b hr', ?_⟩
    change t ∈ F (b (F r.val))
    rwa [hb' _ hr']

end Pack

open Filter Topology

/-- A positive function of polynomial growth admits almost constant ratios
across intervals of any prescribed length. -/
private theorem ratio (M : ℝ → ℝ) (hM : 0 < M 0)
    (hg : ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ x : ℝ, 0 ≤ x → M x ≤ A * (x + 1) ^ d)
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ x : ℝ, 0 ≤ x ∧ M (x + L) ≤ (1 + ε) * M x := by
  obtain ⟨A, d, hA, hB⟩ := hg
  by_contra! h
  have hpow (n : ℕ) : M 0 * (1 + ε) ^ n ≤ M (n * L) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, pow_succ, ← mul_assoc, mul_comm _ (1 + ε)]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (h _ (by positivity)).le
  let r := (1 + ε)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hl := ((tendsto_pow_const_mul_const_pow_of_lt_one d hr.le hr').comp
    (tendsto_add_atTop_nat 1)).div_const r
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc,
    mul_div_cancel_right₀ _ hr.ne', zero_div] at hl
  have ht := hl.const_mul (A * (L + 1) ^ d)
  rw [mul_zero] at ht
  apply hM.not_ge
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  change _ ≤ A * (L + 1) ^ d * (((n : ℝ) + 1) ^ d * ((1 + ε)⁻¹) ^ n)
  rw [← mul_assoc, mul_assoc A, ← mul_pow, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (hpow n).trans ((hB _ (by positivity)).trans ?_)
  gcongr
  nlinarith

section Truncate
variable [MeasurableSpace Γ] [BorelSpace Γ] [T2Space Γ]

omit [IsTopologicalGroup Γ] [BorelSpace Γ] [T2Space Γ] in
/-- The same compact height ball works for the mass comparison and for
packing all torus elements that can occur in the prescribed translates. -/
theorem cutoff (T : Subgroup Γ) (dt : Measure T) [dt.IsHaarMeasure]
    (h : Γ → ℝ) (h1 : h 1 = 0) (hi : ∀ g, h g⁻¹ = h g)
    (hm : ∀ x y, h (x * y) ≤ h x + h y) (hct : Continuous h)
    (hc : ∀ x, IsCompact {g | h g ≤ x}) (ho : ∀ x, IsOpen {g | h g ≤ x})
    (ht : IsClosed (T : Set Γ))
    (hg : ∃ (A : ℝ) (d : ℕ), 0 < A ∧ ∀ x : ℝ, 0 ≤ x →
      dt.real {t : T | h t.val ≤ x} ≤ A * (x + 1) ^ d)
    {C : Set Γ} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Set Γ) (U V : Set T) (m : ℝ), IsCompact D ∧ IsOpen D ∧
      IsCompact U ∧ IsCompact V ∧ 0 < m ∧ dt.real V ≤ 2 * m ∧
      (∀ t ∈ U, ∀ j : T, j.val ∈ C → t * j ∈ V) ∧
      ∀ b ∈ C, ∀ c ∈ C, |dt.real {t : T | b * t.val * c ∈ D} - m| ≤ ε * m ∧
        {t : T | b * t.val * c ∈ D} ⊆ U := by
  let B := fun x => {t : T | h t.val ≤ x}
  have hB (x) : IsCompact (B x) := ht.isClosedEmbedding_subtypeVal.isCompact_preimage (hc x)
  have hp (x) (hx : 0 ≤ x) : 0 < dt.real (B x) := by
    have hbo : IsOpen (B x) := (ho x).preimage continuous_subtype_val
    exact ENNReal.toReal_pos (hbo.measure_pos dt
      ⟨1, show h (1 : T).val ≤ x from h1.le.trans hx⟩).ne' (hB x).measure_lt_top.ne
  obtain ⟨k, hk⟩ := (hC.insert 1).bddAbove_image hct.continuousOn
  have hk0 : 0 ≤ k := h1.ge.trans (hk (Set.mem_image_of_mem _ (Set.mem_insert _ _)))
  have hbk (g) (hgc : g ∈ C) : h g ≤ k := hk (Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ hgc))
  obtain ⟨x, hx, hx'⟩ := ratio (fun x => dt.real (B x)) (hp _ le_rfl) hg
    (show 0 ≤ 5 * k by positivity) (lt_min hε zero_lt_one)
  let D := {g | h g ≤ x + 2 * k}
  have hmx := hp _ hx
  have he : dt.real (B (x + 5 * k)) ≤ 2 * dt.real (B x) :=
    hx'.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (1 : ℝ)]) hmx.le)
  refine ⟨D, B (x + 4 * k), B (x + 5 * k), dt.real (B x), hc _, ho _, hB _, hB _, hmx, he,
    ?_, fun b hb c hc' => ?_⟩
  · intro t htt j hj
    change h t.val ≤ x + 4 * k at htt
    change h (t.val * j.val) ≤ x + 5 * k
    linarith [hm t.val j.val, hbk j.val hj]
  let Q := {t : T | b * t.val * c ∈ D}
  have hlow : B x ⊆ Q := by
    intro t htt
    change h t.val ≤ x at htt
    change h (b * t.val * c) ≤ x + 2 * k
    linarith [hm (b * t.val) c, hm b t.val, hbk b hb, hbk c hc']
  have hupp : Q ⊆ B (x + 4 * k) := by
    intro t htt
    change h (b * t.val * c) ≤ x + 2 * k at htt
    change h t.val ≤ x + 4 * k
    have hleft := hm b⁻¹ (b * t.val * c)
    have hright := hm (t.val * c) c⁻¹
    rw [hi, ← mul_assoc, inv_mul_cancel_left] at hleft
    rw [hi, mul_inv_cancel_right] at hright
    linarith [hbk b hb, hbk c hc']
  have hf : dt Q < ⊤ := (measure_mono hupp).trans_lt (hB _).measure_lt_top
  refine ⟨?_, hupp⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hlow hf.ne))]
  have hupp' : Q ⊆ B (x + 5 * k) := fun t ht =>
    (show h t.val ≤ x + 4 * k from hupp ht).trans (by linarith)
  have hq : dt.real Q ≤ (1 + min ε 1) * dt.real (B x) :=
    (measureReal_mono hupp' (hB _).measure_lt_top.ne).trans hx'
  change dt.real Q - _ ≤ _
  linarith [mul_le_mul_of_nonneg_right (min_le_left ε (1 : ℝ)) hmx.le]

end Truncate
end Langlands.Endoscopy.LieKernel.CartanTruncation
