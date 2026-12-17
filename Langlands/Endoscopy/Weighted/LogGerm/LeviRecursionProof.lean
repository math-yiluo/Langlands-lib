import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursion
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Mathlib.Algebra.BigOperators.Fin

/-! # Power savings and finite substitution in the logarithmic descent rows -/

open Filter Topology Langlands.LocalField

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]
  {P Q S : Finset (I → ℤ)} {d : Torus F I → ℝ}

/-- The second factor of the difference stays bounded away from zero near one. -/
private theorem root_bounds [CharZero F] (hd : IsRadius d) {α : I → ℤ} (hα : α ∈ S)
    {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in 𝓝 (1 : Torus F I), a ∈ domain S d c →
      K * d a < residueNormalizedAbsoluteValue F ((eval α a : F) - (eval α a : F)⁻¹) ∧
      residueNormalizedAbsoluteValue F ((eval α a : F) - (eval α a : F)⁻¹) ≤ 1 := by
  let N := residueNormalizedAbsoluteValue F
  let x := fun a : Torus F I => (eval α a : F)
  have he : Continuous (eval (F := F) α) := by
    unfold eval
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (α i)
  have hx : Tendsto x (𝓝 1) (𝓝 1) := by
    simpa [x, eval, Function.comp_def] using (Units.continuous_val.comp he).tendsto 1
  have hi : Tendsto (fun a => (x a)⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using hx.inv₀ one_ne_zero
  have hN : Continuous N := Plancherel.continuous_residueNormalizedAbsoluteValue F
  have hsub : Tendsto (fun a => N (x a - (x a)⁻¹)) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      (hN.tendsto _).comp (hx.sub hi)
  have hadd : Tendsto (fun a => N (1 + (x a)⁻¹)) (𝓝 1) (𝓝 (N 2)) := by
    simpa only [Function.comp_def, one_add_one_eq_two] using
      (hN.tendsto _).comp (hi.const_add 1)
  have htwo : 0 < N 2 := N.pos (by norm_num)
  refine ⟨c * (N 2 / 2), mul_pos hc (half_pos htwo), ?_⟩
  filter_upwards [hsub.eventually (gt_mem_nhds zero_lt_one),
    hadd.eventually (lt_mem_nhds (half_lt_self htwo))] with a hs ha hdom
  refine ⟨?_, hs.le⟩
  have hne : x a ≠ 0 := (eval α a).ne_zero
  have hfac : x a - (x a)⁻¹ = (x a - 1) * (1 + (x a)⁻¹) := by
    rw [sub_mul, mul_add, mul_one, mul_inv_cancel₀ hne, one_mul,
      add_comm (1 : F) (x a)⁻¹, add_sub_add_right_eq_sub]
  change c * (N 2 / 2) * d a < N (x a - (x a)⁻¹)
  rw [hfac, map_mul, mul_right_comm]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hdom α hα) ha.le (mul_nonneg hc.le (hd.1 a))
    ((half_pos htwo).trans ha)

/-- Absorb a root logarithm using half of the original saving. -/
theorem logError : LogErrorStatement.{u} := by
  intro F _ _ _ _ _ I _ S d hd α hα r hr f hf c hc
  obtain ⟨C, hC, hbound⟩ := hf c hc
  obtain ⟨K, hK, hroot⟩ := root_bounds hd hα hc
  have hp := half_pos hr
  have hk := Real.rpow_pos_of_pos hK (r / 2)
  refine ⟨(1 / (r / 2) / K ^ (r / 2)) * C, mul_pos (div_pos (one_div_pos.mpr hp) hk) hC, ?_⟩
  filter_upwards [hbound, hroot] with a ha he hdom
  let y := residueNormalizedAbsoluteValue F ((eval α a : F) - (eval α a : F)⁻¹)
  obtain ⟨hl, hu⟩ := he hdom
  have hy : 0 < y := lt_of_le_of_lt (mul_nonneg hK.le (hd.1 a)) hl
  have hlog : |Real.log y| * d a ^ (r / 2) ≤ 1 / (r / 2) / K ^ (r / 2) := by
    rw [le_div_iff₀ hk, mul_assoc, mul_comm (d a ^ (r / 2)), ← Real.mul_rpow hK.le (hd.1 a)]
    have h := Real.abs_log_mul_self_rpow_lt y (r / 2) hy hu hp
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy _)] at h
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hK.le (hd.1 a)) hl.le hp.le)
      (abs_nonneg (Real.log y))).trans h.le
  rw [Pi.mul_apply, norm_mul, monomial, Fintype.prod_unique, Complex.norm_real, Real.norm_eq_abs]
  have hpow : d a ^ r = d a ^ (r / 2) * d a ^ (r / 2) := by
    rw [← Real.rpow_add_of_nonneg (hd.1 a) hp.le hp.le, add_halves]
  calc
    |Real.log y| * ‖f a‖ ≤ |Real.log y| * (C * d a ^ r) :=
      mul_le_mul_of_nonneg_left (ha hdom) (abs_nonneg _)
    _ = |Real.log y| * d a ^ (r / 2) * (C * d a ^ (r / 2)) := by
      rw [hpow]
      ring
    _ ≤ _ := by
      rw [mul_assoc (1 / (r / 2) / K ^ (r / 2))]
      exact mul_le_mul_of_nonneg_right hlog (mul_nonneg hC.le (Real.rpow_nonneg (hd.1 a) _))

/-- Enlarging the root set preserves each product and hence the positive span. -/
theorem positiveSpan_mono (h : P ⊆ S) : positiveSpan F P ≤ positiveSpan F S := by
  apply Submodule.span_mono
  rintro _ ⟨n, hn, α, hα, rfl⟩
  exact ⟨n, hn, α, ⟨fun i => h (hα.1 i), hα.2⟩, rfl⟩

omit [Fintype I] in
private theorem permitted_span_le {n : ℕ} {α : Fin n → I → ℤ} (hα : Permitted P α) :
    Submodule.span ℝ (Set.range (fun i j => (α i j : ℝ))) ≤ characterSpan P := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨α i, hα.1 i, rfl⟩

private theorem products_mul (hP : P ⊆ S) (hQ : Q ⊆ S)
    (hdis : Disjoint (characterSpan P) (characterSpan Q))
    {f g : Torus F I → ℂ} (hf : f ∈ products F P) (hg : g ∈ products F Q) :
    f * g ∈ products F S := by
  obtain ⟨n, hn, α, hα, rfl⟩ := hf
  obtain ⟨m, _, β, hβ, rfl⟩ := hg
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  let γ := Sum.elim α β ∘ e.symm
  refine ⟨n + m, Nat.add_pos_left hn m, γ, ⟨?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [γ, Function.comp_apply, Equiv.symm_apply_apply]
    cases j with
    | inl j => exact hP (hα.1 j)
    | inr j => exact hQ (hβ.1 j)
  · rw [← linearIndependent_equiv e]
    simp only [Function.comp_def, γ, Equiv.symm_apply_apply]
    exact linearIndependent_sum.mpr ⟨hα.2, hβ.2,
      hdis.mono (permitted_span_le hα) (permitted_span_le hβ)⟩
  · funext a
    simp only [Pi.mul_apply, monomial]
    rw [← e.prod_comp, Fintype.prod_sum_type]
    simp only [γ, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- Disjoint character spans allow concatenation of permitted families. -/
theorem disjointProduct : DisjointProductStatement.{u} := by
  intro F _ _ _ _ I _ P Q S hP hQ hdis f hf g hg
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem _ _ hx hy => exact Submodule.subset_span (products_mul hP hQ hdis hx hy)
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | add_right _ _ _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul_left c _ _ _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  | smul_right c _ _ _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

section Calculus

variable {f g v w : Torus F I → ℂ}

theorem Equivalent.refl (S : Finset (I → ℤ)) (hd : IsRadius d) (f : Torus F I → ℂ) :
    Equivalent S d f f := by
  refine ⟨1, one_pos, fun _ _ => ⟨1, one_pos, Eventually.of_forall fun a _ => ?_⟩⟩
  simpa using hd.1 a

theorem Equivalent.symm (h : Equivalent S d f g) : Equivalent S d g f := by
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, hr, fun c hc => ?_⟩
  obtain ⟨C, hC, h₁⟩ := he c hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [h₁] with a ha hdom
  rw [Pi.sub_apply, norm_sub_rev]
  exact ha hdom

/-- Two errors can use the smaller of their exponents on a common neighborhood. -/
theorem Equivalent.add (hf : Equivalent S d f v) (hd : IsRadius d) (hg : Equivalent S d g w) :
    Equivalent S d (f + g) (v + w) := by
  obtain ⟨r, hr, he⟩ := hf
  obtain ⟨s, hs, he'⟩ := hg
  have hmin := lt_min hr hs
  refine ⟨min r s, hmin, ?_⟩
  rw [add_sub_add_comm]
  intro c hc
  obtain ⟨A, hA, h₁⟩ := he c hc
  obtain ⟨B, hB, h₂⟩ := he' c hc
  refine ⟨A + B, add_pos hA hB, ?_⟩
  filter_upwards [h₁, h₂, hd.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb hsmall hdom
  rw [Pi.add_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((ha hdom).trans ?_) ((hb hdom).trans ?_))
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (hd.1 a) hsmall.le hmin.le (min_le_left r s)) hA.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' (hd.1 a) hsmall.le hmin.le (min_le_right r s)) hB.le

theorem Equivalent.smul (hf : Equivalent S d f v) (z : ℂ) :
    Equivalent S d (z • f) (z • v) := by
  obtain ⟨r, hr, he⟩ := hf
  refine ⟨r, hr, ?_⟩
  rw [← smul_sub]
  intro c hc
  obtain ⟨C, hC, h₁⟩ := he c hc
  refine ⟨(‖z‖ + 1) * C, mul_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos) hC, ?_⟩
  filter_upwards [h₁] with a ha hdom
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (ha hdom) (norm_nonneg _)
    (add_nonneg (norm_nonneg _) zero_le_one)

private theorem equivalent_sum {ι : Type} (hd : IsRadius d) (s : Finset ι)
    {u v : ι → Torus F I → ℂ} (h : ∀ i, Equivalent S d (u i) (v i)) :
    Equivalent S d (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Equivalent.refl _ hd _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add hd ih

/-- Iterating the single-factor estimate and extending by linearity permits
multiplication by every member of the positive span. -/
theorem Equivalent.mul_of_mem [CharZero F] (hf : Equivalent S d f v) (hd : IsRadius d)
    (hg : g ∈ positiveSpan F S) : Equivalent S d (g * f) (g * v) := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, _, α, hα, rfl⟩ := hu
    let L (i : Fin n) : Torus F I → ℂ := monomial (fun _ : Fin 1 => α i)
    have hprod : monomial (F := F) α = ∏ i, L i := by
      funext a
      simp only [Finset.prod_apply, L, monomial, Fintype.prod_unique]
    rw [hprod]
    suffices h : ∀ f v, Equivalent S d f v →
        Equivalent S d ((∏ i, L i) * f) ((∏ i, L i) * v) from h f v hf
    refine Finset.prod_induction L
      (fun p => ∀ f v, Equivalent S d f v → Equivalent S d (p * f) (p * v)) ?_ ?_ ?_
    · intro p q hp hq f v h
      rw [mul_assoc, mul_assoc]
      exact hp _ _ (hq _ _ h)
    · intro f v h
      simpa only [one_mul] using h
    · rintro i _ f v ⟨r, hr, he⟩
      refine ⟨r / 2, half_pos hr, ?_⟩
      rw [← mul_sub]
      exact logError F I S d hd (α i) (hα.1 i) r hr _ he
  | zero => rw [zero_mul, zero_mul]; exact Equivalent.refl _ hd _
  | add _ _ _ _ ih₁ ih₂ =>
    rw [add_mul, add_mul]
    exact ih₁.add hd ih₂
  | smul z _ _ ih =>
    rw [smul_mul_assoc, smul_mul_assoc]
    exact ih.smul z

end Calculus

/-- Linearity for expansions, retaining the chosen constants. -/
theorem expansionLinear : ExpansionLinearStatement.{u} := by
  intro F _ _ _ _ _ I _ S d hd
  refine ⟨⟨0, ⟨0, Submodule.zero_mem _, ?_⟩, Equivalent.refl S hd _⟩, ?_, ?_⟩
  · exact Eventually.of_forall fun a _ => (zero_add (0 : ℂ)).symm
  · rintro f g c e ⟨u, ⟨p, hp, hu⟩, hf⟩ ⟨v, ⟨q, hq, hv⟩, hg⟩
    refine ⟨u + v, ⟨p + q, Submodule.add_mem _ hp hq, ?_⟩, hf.add hd hg⟩
    filter_upwards [hu, hv] with a ha hb hreg
    rw [Pi.add_apply, ha hreg, hb hreg, Pi.add_apply, add_add_add_comm]
  · rintro f c ⟨u, ⟨p, hp, hu⟩, hf⟩ z
    refine ⟨z • u, ⟨z • p, Submodule.smul_mem _ z hp, ?_⟩, hf.smul z⟩
    filter_upwards [hu] with a ha hreg
    rw [Pi.smul_apply, ha hreg, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_add]

private theorem solve_row {k f p q : Torus F I → ℂ} (hd : IsRadius d)
    (hrow : Equivalent S d k (f + p)) (hcorr : Equivalent S d p q) :
    Equivalent S d f (k - q) := by
  obtain ⟨r, hr, he⟩ := hrow.add hd hcorr
  rw [add_right_comm f p q, add_sub_add_right_eq_sub, sub_add_eq_sub_sub, sub_right_comm] at he
  exact Equivalent.symm ⟨r, hr, he⟩

namespace LeviDiagram

variable (D : LeviDiagram S)

omit [Fintype I] in
/-- A nonzero root from the larger Levi is missing from its partner. -/
theorem card_partner_lt (h : D.Ambient) (l : D.Term h) (j : D.Partner h l) :
    (D.roots (D.partner h l j)).card < (D.roots h).card := by
  refine Finset.card_lt_card ⟨D.subPartner h l j, ?_⟩
  intro hsub
  obtain ⟨α, hα, hne⟩ := D.positive h l
  have hz := Submodule.disjoint_def.mp (D.disjoint h l j) (fun i => (α i : ℝ))
    (Submodule.subset_span ⟨α, hα, rfl⟩)
    (Submodule.subset_span ⟨α, hsub (D.sub h l hα), rfl⟩)
  apply hne
  funext i
  simpa using congrFun hz i

variable {b f v : D.Ambient → Torus F I → ℂ} {c : D.Ambient → ℂ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
private theorem correction_eq_sum (b f : D.Ambient → Torus F I → ℂ) (h : D.Ambient) :
    D.correction b f h = ∑ l : D.Term h, ∑ j : D.Partner h l,
      (D.d h l j : ℂ) • (b (D.larger h l) * f (D.partner h l j)) := by
  funext a
  simp only [correction, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Each summand contains the positive factor from the larger Levi, even
when the partner contributes just its constant. -/
private theorem correction_mem (h : D.Ambient)
    (hb : ∀ l, b (D.larger h l) ∈ positiveSpan F (D.roots (D.larger h l)))
    (hv : ∀ l j, v (D.partner h l j) - (fun _ => c (D.partner h l j)) ∈
      positiveSpan F (D.roots (D.partner h l j))) :
    D.correction b v h ∈ positiveSpan F (D.roots h) := by
  rw [D.correction_eq_sum]
  refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have hprod := disjointProduct F I _ _ _ (D.sub h l) (D.subPartner h l j) (D.disjoint h l j)
    _ (hb l) _ (hv l j)
  have hconst := (positiveSpan F (D.roots h)).smul_mem (c (D.partner h l j))
    (positiveSpan_mono (D.sub h l) (hb l))
  rw [mul_sub] at hprod
  have heq : b (D.larger h l) * (fun _ => c (D.partner h l j)) =
      c (D.partner h l j) • b (D.larger h l) := by
    funext a
    exact mul_comm _ _
  rw [heq] at hprod
  simpa only [sub_add_cancel] using Submodule.add_mem _ hprod hconst

/-- All errors are measured on the common domains for `S`. -/
private theorem correction_congr [CharZero F] (hd : IsRadius d) (h : D.Ambient)
    (hb : ∀ l, b (D.larger h l) ∈ positiveSpan F (D.roots (D.larger h l)))
    (hv : ∀ l j, Equivalent S d (f (D.partner h l j)) (v (D.partner h l j))) :
    Equivalent S d (D.correction b f h) (D.correction b v h) := by
  rw [D.correction_eq_sum, D.correction_eq_sum]
  refine equivalent_sum hd _ fun l => equivalent_sum hd _ fun j => ?_
  exact ((hv l j).mul_of_mem hd (positiveSpan_mono (D.within _) (hb l))).smul _

end LeviDiagram

/-- The number of roots in a row bounds the depth of substitution. -/
theorem leviRecursion : LeviRecursionStatement.{u} := by
  intro F _ _ _ _ _ I _ S d hd D b f c hb hrow
  refine ⟨D.card_partner_lt, ?_⟩
  have aux : ∀ n h, (D.roots h).card ≤ n →
      D.approximate b c n h - (fun _ => c h) ∈ positiveSpan F (D.roots h) ∧
      Equivalent S d (f h) (D.approximate b c n h) := by
    intro n
    induction n with
    | zero =>
      intro h hcard
      have hz : D.correction b f h = 0 := by
        rw [D.correction_eq_sum]
        apply Finset.sum_eq_zero
        intro l _
        obtain ⟨α, hα, _⟩ := D.positive h l
        exact ((Finset.card_pos.mpr ⟨α, D.sub h l hα⟩).not_ge hcard).elim
      rw [LeviDiagram.approximate, sub_self]
      refine ⟨Submodule.zero_mem _, ?_⟩
      simpa only [hz, add_zero] using (hrow h).symm
    | succ n ih =>
      intro h hcard
      have hp (l : D.Term h) (j : D.Partner h l) := ih (D.partner h l j)
        (Nat.le_of_lt_succ ((D.card_partner_lt h l j).trans_le hcard))
      rw [LeviDiagram.approximate, sub_sub_cancel_left]
      refine ⟨Submodule.neg_mem _ (D.correction_mem (c := c) h (hb h) fun l j => (hp l j).1),
        solve_row hd (hrow h) (D.correction_congr hd h (hb h) fun l j => (hp l j).2)⟩
  intro n h hcard
  obtain ⟨hm, he⟩ := aux n h hcard
  refine ⟨hm, he, D.approximate b c n h, ⟨_, positiveSpan_mono (D.within h) hm, ?_⟩, he⟩
  exact Eventually.of_forall fun a _ => (add_sub_cancel _ _).symm

/-- The logarithmic calculus and complementary Levi recursion. -/
theorem logarithmicDescent : LogarithmicDescentStatement.{u} :=
  ⟨logError, disjointProduct, expansionLinear, leviRecursion⟩

end Langlands.Endoscopy.Weighted.LogGerm
