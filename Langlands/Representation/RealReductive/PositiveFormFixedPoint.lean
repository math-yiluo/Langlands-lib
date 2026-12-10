import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Fixed points of isometries and lower bounds for symmetric maps

Two facts about a finite-dimensional real vector space `E` with a positive definite symmetric
bilinear form `B`:

* `exists_fixed_mem_of_isometry`: a `B`-isometry `T` that maps a nonempty set
  `K = {x ∈ V | β i ≤ φ i x for all i}` (a subspace `V` cut by closed half-spaces) into itself
  fixes a point of `K`, namely the point of `K` of least `B`-norm;
* `exists_pos_mul_le_of_isSymmetric`: for a `B`-symmetric endomorphism `S`, there is `c > 0`
  with `c B(b, b) ≤ B(S b, b)` for every `b` in the sum of the eigenspaces of `S` for positive
  eigenvalues.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The inner product space structure on `E` given by a positive definite symmetric form. -/
@[reducible] private def positiveFormCore (B : LinearMap.BilinForm ℝ E) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hsymm : ∀ x y, B x y = B y x) : InnerProductSpace.Core ℝ E where
  inner x y := B x y
  conj_inner_symm x y := by
    change (starRingEnd ℝ) (B y x) = B x y
    rw [starRingEnd_apply, star_trivial, hsymm]
  re_inner_nonneg x := by
    rw [RCLike.re_to_real]
    by_cases hx : x = 0
    · subst hx
      simp
    · exact (hpos x hx).le
  add_left x y z := by
    change B (x + y) z = B x z + B y z
    rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change B (r • x) y = (starRingEnd ℝ) r * B x y
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
  definite x hx := by
    by_contra h
    exact (hpos x h).ne' hx

/-- **A `B`-isometry preserving a nonempty polyhedral set fixes one of its points.** Let `B` be
positive definite and symmetric, `T` a linear map with `B (T x) (T y) = B x y`, and
`K = {x ∈ V | β i ≤ φ i x for all i}`. If `T` maps `K` into itself and `K` is nonempty, then
`T` fixes a point of `K`: the point `v` of `K` with least `B v v` satisfies
`B v v ≤ B v (T v)`, so `B (T v - v) (T v - v) = 2 (B v v - B v (T v)) ≤ 0`. -/
theorem exists_fixed_mem_of_isometry (B : LinearMap.BilinForm ℝ E)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hsymm : ∀ x y, B x y = B y x) (T : E →ₗ[ℝ] E)
    (hT : ∀ x y, B (T x) (T y) = B x y) (V : Submodule ℝ E) {ι : Type*} (φ : ι → E →ₗ[ℝ] ℝ)
    (β : ι → ℝ) (hK : ∀ x ∈ V, (∀ i, β i ≤ φ i x) → T x ∈ V ∧ ∀ i, β i ≤ φ i (T x))
    {x₀ : E} (hx₀V : x₀ ∈ V) (hx₀ : ∀ i, β i ≤ φ i x₀) :
    ∃ x ∈ V, (∀ i, β i ≤ φ i x) ∧ T x = x := by
  let core := positiveFormCore B hpos hsymm
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ E from inferInstance)
  have hinner : ∀ x y : E, inner ℝ x y = B x y := fun _ _ => rfl
  let K : Set E := (V : Set E) ∩ ⋂ i, {x | β i ≤ φ i x}
  have hmem : ∀ x, x ∈ K ↔ x ∈ V ∧ ∀ i, β i ≤ φ i x := fun x => by
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    rw [hmem] at hx hy ⊢
    refine ⟨V.add_mem (V.smul_mem a hx.1) (V.smul_mem b hy.1), fun i => ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2 i) hb
    calc β i = a * β i + b * β i := by rw [← add_mul, hab, one_mul]
      _ ≤ a * φ i x + b * φ i y := add_le_add h1 h2
  have hclosed : IsClosed K := by
    refine V.closed_of_finiteDimensional.inter (isClosed_iInter fun i => ?_)
    exact isClosed_le continuous_const (φ i).continuous_of_finiteDimensional
  have hcomplete : IsComplete K := hclosed.isComplete
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex ⟨x₀, (hmem x₀).mpr ⟨hx₀V, hx₀⟩⟩
    hcomplete hconv 0
  have hvK' := (hmem v).mp hvK
  have hTv : T v ∈ K := (hmem _).mpr (hK v hvK'.1 hvK'.2)
  have hle := (norm_eq_iInf_iff_real_inner_le_zero hconv hvK).mp hv (T v) hTv
  rw [hinner, zero_sub, map_neg, LinearMap.neg_apply, map_sub, neg_sub, sub_nonpos] at hle
  refine ⟨v, hvK'.1, hvK'.2, ?_⟩
  by_contra hne
  have hpos' := hpos (T v - v) (sub_ne_zero.mpr hne)
  have hexp : B (T v - v) (T v - v) = 2 * (B v v - B (T v) v) := by
    simp only [map_sub, LinearMap.sub_apply, hT, hsymm v (T v)]
    ring
  rw [hexp] at hpos'
  have h3 := hsymm v (T v)
  linarith

/-- **A lower bound for a symmetric map on its positive eigenspaces.** For a `B`-symmetric
endomorphism `S` of `E`, there is `c > 0` with `c B(b, b) ≤ B(S b, b)` for every `b` in the sum
of the eigenspaces of `S` for positive eigenvalues: in an orthonormal eigenbasis `(e_i)` with
eigenvalues `λ_i`, such a `b` has `⟨e_i, b⟩ = 0` whenever `λ_i ≤ 0`, so
`B(S b, b) = ∑ λ_i ⟨e_i, b⟩²` and `c` is the least positive `λ_i`. -/
theorem exists_pos_mul_le_of_isSymmetric (B : LinearMap.BilinForm ℝ E)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hsymm : ∀ x y, B x y = B y x) (S : E →ₗ[ℝ] E)
    (hS : ∀ x y, B (S x) y = B x (S y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ b ∈ ⨆ μ : {μ : ℝ // 0 < μ}, Module.End.eigenspace S μ.val,
      c * B b b ≤ B (S b) b := by
  let core := positiveFormCore B hpos hsymm
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ E from inferInstance)
  have hinner : ∀ x y : E, inner ℝ x y = B x y := fun _ _ => rfl
  have hsymmS : S.IsSymmetric := fun x y => by rw [hinner, hinner, hS]
  let e := hsymmS.eigenvectorBasis rfl
  let lam := hsymmS.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have he : ∀ i, S (e i) = lam i • e i := fun i => by
    exact hsymmS.apply_eigenvectorBasis rfl i
  -- the coefficients of `b` along eigenvectors with nonpositive eigenvalue vanish
  have hvanish : ∀ b ∈ ⨆ μ : {μ : ℝ // 0 < μ}, Module.End.eigenspace S μ.val, ∀ i, lam i ≤ 0 →
      B (e i) b = 0 := by
    intro b hb i hi
    refine Submodule.iSup_induction (fun μ : {μ : ℝ // 0 < μ} => Module.End.eigenspace S μ.val)
      (motive := fun b => B (e i) b = 0) hb (fun μ x hx => ?_) (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    have hSx := Module.End.mem_eigenspace_iff.mp hx
    have h1 : B (S (e i)) x = B (e i) (S x) := hS _ _
    rw [he, hSx, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h1
    have hne : lam i ≠ μ.val := ne_of_lt (lt_of_le_of_lt hi μ.2)
    have h2 : (lam i - μ.val) * B (e i) x = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  -- the constant
  obtain ⟨c, hc, hci⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, 0 < lam i → c ≤ lam i := by
    let s := Finset.univ.filter fun i => 0 < lam i
    by_cases hs : s.Nonempty
    · refine ⟨s.inf' hs lam, (Finset.lt_inf'_iff hs).mpr fun i hi => ?_, fun i hi => ?_⟩
      · exact (Finset.mem_filter.mp hi).2
      · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    · refine ⟨1, one_pos, fun i hi => absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩ hs⟩
  refine ⟨c, hc, fun b hb => ?_⟩
  have hsum1 : B b b = ∑ i, B (e i) b * B (e i) b := by
    rw [← hinner, ← e.sum_inner_mul_inner b b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner, hinner, hsymm b (e i)]
  have hsum2 : B (S b) b = ∑ i, lam i * (B (e i) b * B (e i) b) := by
    rw [← hinner, ← e.sum_inner_mul_inner (S b) b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner, hinner, hS, he, map_smul, smul_eq_mul, hsymm b (e i)]
    ring
  rw [hsum1, hsum2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : 0 < lam i
  · exact mul_le_mul_of_nonneg_right (hci i hi) (mul_self_nonneg _)
  · rw [hvanish b hb i (not_lt.mp hi), mul_zero, mul_zero, mul_zero]

end Langlands.RealReductive
