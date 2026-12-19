import Langlands.LinearAlgebra.GMFamiliesRoots

/-! # Lattice points of chambers and refinement of a face by a chamber of its Levi -/

noncomputable section

open scoped RealInnerProductSpace Topology
open Classical

namespace Langlands.GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A root whose restriction to `a` vanishes is orthogonal to `a`. -/
theorem inner_eq_zero_of_restrictedRoot_eq_zero {a : Submodule ℝ E}
    {α x : E} (hα : restrictedRoot a α = 0) (hx : x ∈ a) : ⟪α, x⟫ = 0 := by
  have h : ⟪(restrictedRoot a α : E), x⟫ = ⟪α, x⟫ := by
    change ⟪a.starProjection α, x⟫ = ⟪α, x⟫
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hx]
  rw [← h, hα, Submodule.coe_zero, inner_zero_left]

omit [FiniteDimensional ℝ E] in
/-- **Lattice points of open cones.** If an open set `U` of `E`, stable under multiplication by
positive integers, meets the real span of an additive subgroup `Λ` of `E` at a point, then it
contains a point of `Λ`. -/
theorem exists_mem_addSubgroup_of_isOpen {Λ : AddSubgroup E} {U : Set E} (hU : IsOpen U)
    (hcone : ∀ x ∈ U, ∀ n : ℕ, 0 < n → (n : ℝ) • x ∈ U) {h : E} (hh : h ∈ U)
    (hspan : h ∈ Submodule.span ℝ (Λ : Set E)) : ∃ x ∈ Λ, x ∈ U := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hspan
  let Φ : (Fin n → ℝ) → E := fun c => ∑ i, c i • (g i : E)
  have hΦ : Continuous Φ := by fun_prop
  have hV : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ
  have hf : f ∈ Φ ⁻¹' U := by
    change Φ f ∈ U
    simpa [Φ, hfg] using hh
  have hd : DenseRange (fun (q : Fin n → ℚ) (i : Fin n) => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open hV ⟨f, hf⟩
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  have hdvd : ∀ i, (q i).den ∣ D := fun i =>
    Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨(D : ℝ) • Φ (fun i => (q i : ℝ)), ?_, hcone _ hq D hD⟩
  have hint : ∀ i, ((D : ℝ) * (q i : ℝ)) = (((D / (q i).den : ℕ) : ℤ) * (q i).num : ℤ) := by
    intro i
    obtain ⟨e, he⟩ := hdvd i
    have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_nz
    rw [he, Nat.mul_div_cancel_left _ (q i).den_pos]
    push_cast
    rw [← Rat.num_div_den (q i)]
    push_cast
    rw [Rat.num_div_den]
    field_simp
  have : (D : ℝ) • Φ (fun i => (q i : ℝ)) =
      ∑ i, (((D / (q i).den : ℕ) : ℤ) * (q i).num : ℤ) • (g i : E) := by
    simp only [Φ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint i, Int.cast_smul_eq_zsmul]
  rw [this]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (g i).2 _

/-- **Lattice points of chambers.** If `Λ ⊆ a` is an additive subgroup spanning `a`, every
chamber of `R` in `a` is the set of roots positive at a regular point of `Λ`. -/
theorem exists_mem_addSubgroup_of_mem_parabolics {R : Finset E}
    {a : Submodule ℝ E} {Λ : AddSubgroup E} (hΛa : ∀ x ∈ Λ, x ∈ a)
    (hspan : a ≤ Submodule.span ℝ (Λ : Set E)) {S : Finset E} (hS : S ∈ parabolics R a) :
    ∃ x ∈ Λ, IsRegular R a x ∧ posSet R x = S := by
  obtain ⟨h, hh, rfl⟩ := mem_parabolics_iff.mp hS
  let U : Set E := {x | ∀ α ∈ R, ⟪α, h⟫ ≠ 0 → 0 < ⟪α, h⟫ * ⟪α, x⟫}
  have hU : IsOpen U := by
    have : U = ⋂ α ∈ R, {x | ⟪α, h⟫ ≠ 0 → 0 < ⟪α, h⟫ * ⟪α, x⟫} := by
      ext x; simp [U]
    rw [this]
    refine isOpen_biInter_finset fun α _ => ?_
    by_cases hα : ⟪α, h⟫ = 0
    · simp [hα]
    · simp only [hα, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (by fun_prop)
  have hcone : ∀ x ∈ U, ∀ n : ℕ, 0 < n → (n : ℝ) • x ∈ U := by
    intro x hx n hn α hα hα0
    rw [inner_smul_right, mul_left_comm]
    exact mul_pos (by exact_mod_cast hn) (hx α hα hα0)
  have hhU : h ∈ U := fun α _ hα => mul_self_pos.mpr hα
  obtain ⟨x, hxΛ, hxU⟩ := exists_mem_addSubgroup_of_isOpen hU hcone hhU (hspan hh.1)
  have hxa := hΛa x hxΛ
  have hzero : ∀ α ∈ R, ⟪α, h⟫ = 0 → ⟪α, x⟫ = 0 := by
    intro α hα hα0
    by_contra hne
    have hr : restrictedRoot a α = 0 := by
      by_contra hr
      exact hh.2 α hα hr hα0
    exact hne (inner_eq_zero_of_restrictedRoot_eq_zero hr hxa)
  refine ⟨x, hxΛ, ⟨hxa, fun α hα hr hx0 => ?_⟩, ?_⟩
  · have hh0 := hh.2 α hα hr
    have := hxU α hα hh0
    rw [hx0, mul_zero] at this
    exact lt_irrefl _ this
  · ext α
    simp only [mem_posSet]
    refine and_congr_right fun hα => ?_
    by_cases hα0 : ⟪α, h⟫ = 0
    · rw [hα0, hzero α hα hα0]
    · have hp := hxU α hα hα0
      constructor
      · intro hx
        by_contra hneg
        push Not at hneg
        nlinarith [lt_of_le_of_ne hneg hα0]
      · intro hpos
        by_contra hneg
        push Not at hneg
        nlinarith

omit [FiniteDimensional ℝ E] in
/-- With `R` stable under negation, the roots of the Levi of the face at `q` are the roots
vanishing at `q`. -/
theorem mem_leviRoots_posSet_of_neg {R : Finset E} (hneg : ∀ α ∈ R, -α ∈ R) {q r : E} :
    r ∈ leviRoots R (posSet R q) ↔ r ∈ R ∧ ⟪r, q⟫ = 0 := by
  simp only [leviRoots, Finset.mem_filter, mem_posSet, inner_neg_left]
  constructor
  · rintro ⟨hr, hp, hn⟩
    exact ⟨hr, le_antisymm (not_lt.mp fun h => hp ⟨hr, h⟩)
      (neg_nonpos.mp (not_lt.mp fun h => hn ⟨hneg r hr, h⟩))⟩
  · rintro ⟨hr, h0⟩
    exact ⟨hr, fun h => (lt_irrefl _ (h0 ▸ h.2)), fun h => by
      rw [h0, neg_zero] at h
      exact lt_irrefl _ h.2⟩

omit [FiniteDimensional ℝ E] in
private theorem sign_add_mul {x y n : ℝ} (h : |x| < n * |y|) :
    (0 < x + n * y ↔ 0 < y) ∧ x + n * y ≠ 0 := by
  have hn : 0 ≤ n := by
    by_contra hn
    push Not at hn
    nlinarith [abs_nonneg x, abs_nonneg y]
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [abs_of_neg hy] at h
    have : x + n * y < 0 := by nlinarith [le_abs_self x]
    exact ⟨⟨fun h' => absurd h' (not_lt.mpr this.le), fun h' => absurd h' (not_lt.mpr hy.le)⟩,
      this.ne⟩
  · subst hy
    simp only [abs_zero, mul_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg x))
  · rw [abs_of_pos hy] at h
    have : 0 < x + n * y := by nlinarith [neg_abs_le x]
    exact ⟨⟨fun _ => hy, fun _ => this⟩, this.ne'⟩

/-- **Refinement of a face by a chamber of its Levi.** Let `R` be stable under negation, let
`q ∈ a` cut out the face `Q = posSet R q`, and let `h` be regular in `a` for the roots of the
Levi of `Q`. For all large integers `n`, the point `h + n q` is regular for `R` and its chamber is
`Q ∪ posSet (leviRoots R Q) h`. -/
theorem exists_regular_add_nsmul {R : Finset E} (hneg : ∀ α ∈ R, -α ∈ R)
    {a : Submodule ℝ E} {q h : E} (hq : q ∈ a)
    (hh : IsRegular (leviRoots R (posSet R q)) a h) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsRegular R a (h + (n : ℝ) • q) ∧
      posSet R (h + (n : ℝ) • q) = posSet R q ∪ posSet (leviRoots R (posSet R q)) h := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ α ∈ R, |⟪α, h⟫| / |⟪α, q⟫|)
  refine ⟨N, fun n hn => ?_⟩
  have hbound : ∀ α ∈ R, ⟪α, q⟫ ≠ 0 →
      (0 < ⟪α, h + (n : ℝ) • q⟫ ↔ 0 < ⟪α, q⟫) ∧ ⟪α, h + (n : ℝ) • q⟫ ≠ 0 := by
    intro α hα hα0
    have hq0 : 0 < |⟪α, q⟫| := abs_pos.mpr hα0
    have hle : |⟪α, h⟫| / |⟪α, q⟫| ≤ ∑ β ∈ R, |⟪β, h⟫| / |⟪β, q⟫| :=
      Finset.single_le_sum (f := fun β => |⟪β, h⟫| / |⟪β, q⟫|)
        (fun β _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) hα
    have hlt : |⟪α, h⟫| / |⟪α, q⟫| < n :=
      lt_of_le_of_lt hle (lt_of_lt_of_le hN (by exact_mod_cast hn))
    rw [div_lt_iff₀ hq0] at hlt
    rw [inner_add_right, inner_smul_right]
    exact sign_add_mul hlt
  have hzero : ∀ α, ⟪α, q⟫ = 0 → ⟪α, h + (n : ℝ) • q⟫ = ⟪α, h⟫ := by
    intro α hα
    rw [inner_add_right, inner_smul_right, hα, mul_zero, add_zero]
  refine ⟨⟨a.add_mem hh.1 (a.smul_mem _ hq), fun α hα hr => ?_⟩, ?_⟩
  · by_cases hα0 : ⟪α, q⟫ = 0
    · rw [hzero α hα0]
      exact hh.2 α ((mem_leviRoots_posSet_of_neg hneg).mpr ⟨hα, hα0⟩) hr
    · exact (hbound α hα hα0).2
  · ext α
    simp only [Finset.mem_union, mem_posSet, mem_leviRoots_posSet_of_neg hneg]
    constructor
    · rintro ⟨hα, hpos⟩
      by_cases hα0 : ⟪α, q⟫ = 0
      · rw [hzero α hα0] at hpos
        exact Or.inr ⟨⟨hα, hα0⟩, hpos⟩
      · exact Or.inl ⟨hα, (hbound α hα hα0).1.mp hpos⟩
    · rintro (⟨hα, hpos⟩ | ⟨⟨hα, hα0⟩, hpos⟩)
      · exact ⟨hα, (hbound α hα hpos.ne').1.mpr hpos⟩
      · exact ⟨hα, by rw [hzero α hα0]; exact hpos⟩

end Langlands.GMFamily
