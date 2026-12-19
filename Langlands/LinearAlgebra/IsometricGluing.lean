import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Isometric embeddings of positive definite forms into Euclidean spaces -/

open scoped RealInnerProductSpace

namespace Langlands.LinearAlgebra

universe v v₁ v₂ v₃ w

section Embedding

variable {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric positive definite bilinear form on a finite-dimensional real vector space is the
pullback of the inner product of a Euclidean space `ℝⁿ` (indexed by `ULift (Fin n)`) along a
linear map. -/
theorem exists_linearMap_euclidean_inner_eq (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ (n : ℕ) (e : V →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin n))),
      ∀ x y, ⟪e x, e y⟫ = B x y := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 hB)
  let c : Fin (Module.finrank ℝ V) → ℝ := fun i => Real.sqrt (B (b i) (b i))
  have hc : ∀ i, c i * c i = B (b i) (b i) := fun i =>
    Real.mul_self_sqrt (hpos _ (b.ne_zero i)).le
  let coord : V →ₗ[ℝ] (ULift.{w} (Fin (Module.finrank ℝ V)) → ℝ) :=
    { toFun := fun x i => c i.down * b.repr x i.down
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun r x => by ext i; simp; ring }
  refine ⟨_, (EuclideanSpace.equiv _ ℝ).symm.toLinearMap ∘ₗ coord, fun x y => ?_⟩
  have hxy : B x y = ∑ i, b.repr x i * b.repr y i * B (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      rw [show B (b j) (b i) = 0 from hb hji, mul_zero]
    · simp
  rw [hxy, PiLp.inner_apply, ← (Equiv.ulift.{w} (α := Fin _)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, coord,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp only [EuclideanSpace.equiv, RCLike.inner_apply, conj_trivial]
  change c i * b.repr y i * (c i * b.repr x i) = _
  rw [← hc]
  ring

end Embedding

section Gluing

variable {V₁ : Type v₁} [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
  {V₂ : Type v₂} [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂]
  {W : Type v₃} [AddCommGroup W] [Module ℝ W]

/-- Two finite-dimensional real vector spaces with symmetric positive definite bilinear forms,
which share a subspace `W` on which the two forms agree, embed isometrically into one Euclidean
space `ℝᴺ` (indexed by `ULift (Fin N)`) so that the two embeddings agree on `W`; moreover the
image of the orthogonal complement of `W` in `V₂` is orthogonal to the image of `V₁`. -/
theorem exists_euclidean_gluing (B₁ : LinearMap.BilinForm ℝ V₁) (hB₁ : B₁.IsSymm)
    (hpos₁ : ∀ x, x ≠ 0 → 0 < B₁ x x) (B₂ : LinearMap.BilinForm ℝ V₂) (hB₂ : B₂.IsSymm)
    (hpos₂ : ∀ x, x ≠ 0 → 0 < B₂ x x) (j₁ : W →ₗ[ℝ] V₁) (j₂ : W →ₗ[ℝ] V₂)
    (hj : ∀ a b, B₁ (j₁ a) (j₁ b) = B₂ (j₂ a) (j₂ b)) :
    ∃ (N : ℕ) (e₁ : V₁ →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N)))
      (e₂ : V₂ →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N))),
      (∀ x y, ⟪e₁ x, e₁ y⟫ = B₁ x y) ∧ (∀ x y, ⟪e₂ x, e₂ y⟫ = B₂ x y) ∧
      e₁ ∘ₗ j₁ = e₂ ∘ₗ j₂ ∧ ∀ x y, (∀ a, B₂ (j₂ a) y = 0) → ⟪e₁ x, e₂ y⟫ = 0 := by
  classical
  have hnn₁ : ∀ x, 0 ≤ B₁ x x := fun x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · exact (hpos₁ x h).le
  have hnn₂ : ∀ x, 0 ≤ B₂ x x := fun x => by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · exact (hpos₂ x h).le
  -- The kernel of `j₂` lies in the kernel of `j₁`.
  have hker : LinearMap.ker j₂ ≤ LinearMap.ker j₁ := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    by_contra h
    have := hpos₁ _ h
    simp [hj, ha] at this
  -- The orthogonal decomposition `V₂ = K ⊕ U`, `K = j₂ W`.
  let K := LinearMap.range j₂
  let U := LinearMap.BilinForm.orthogonal B₂ K
  have hKU : IsCompl K U := by
    refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB₂.isRefl
      (LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B₂ hB₂.isRefl ?_)
    refine Submodule.disjoint_def.2 fun x hxK hxU => ?_
    by_contra h
    exact (hpos₂ x h).ne' (hxU x hxK)
  -- The map `K → V₁` sending `j₂ a` to `j₁ a`.
  let φ : K →ₗ[ℝ] V₁ :=
    (LinearMap.ker j₂).liftQ j₁ hker ∘ₗ j₂.quotKerEquivRange.symm.toLinearMap
  have hφ : ∀ a, φ ⟨j₂ a, LinearMap.mem_range_self j₂ a⟩ = j₁ a := by
    intro a
    change (LinearMap.ker j₂).liftQ j₁ hker
      (j₂.quotKerEquivRange.symm ⟨j₂ a, LinearMap.mem_range_self j₂ a⟩) = j₁ a
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hφB : ∀ k k' : K, B₁ (φ k) (φ k') = B₂ k k' := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    rw [hφ, hφ]
    exact hj a b
  -- The form `B₁ ⊕ B₂|U` on `V₁ × U`.
  let B₀ : LinearMap.BilinForm ℝ (V₁ × U) :=
    B₁.compl₁₂ (LinearMap.fst ℝ V₁ U) (LinearMap.fst ℝ V₁ U) +
      B₂.compl₁₂ (U.subtype ∘ₗ LinearMap.snd ℝ V₁ U) (U.subtype ∘ₗ LinearMap.snd ℝ V₁ U)
  have hB₀ : ∀ z z' : V₁ × U, B₀ z z' = B₁ z.1 z'.1 + B₂ z.2 z'.2 := fun _ _ => rfl
  have hB₀s : B₀.IsSymm := ⟨fun z z' => by rw [hB₀, hB₀, hB₁.eq, hB₂.eq]⟩
  have hB₀p : ∀ z, z ≠ 0 → 0 < B₀ z z := by
    rintro ⟨x, u⟩ hz
    rw [hB₀]
    rcases eq_or_ne x 0 with rfl | hx
    · have hu : (u : V₂) ≠ 0 := fun h => hz (by rw [Submodule.coe_eq_zero.1 h]; rfl)
      simpa using hpos₂ _ hu
    · exact add_pos_of_pos_of_nonneg (hpos₁ x hx) (hnn₂ _)
  obtain ⟨N, e, he⟩ := exists_linearMap_euclidean_inner_eq.{_, w} B₀ hB₀s hB₀p
  let p := K.projectionOnto U hKU
  let q := U.projectionOnto K hKU.symm
  have hpq : ∀ v, (p v : V₂) + (q v : V₂) = v := fun v =>
    Submodule.projection_add_projection_eq_self hKU v
  refine ⟨N, e ∘ₗ LinearMap.inl ℝ V₁ U, e ∘ₗ (φ ∘ₗ p).prod q, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [he, hB₀]
  · intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he, hB₀]
    change B₁ (φ (p x)) (φ (p y)) + B₂ (q x : V₂) (q y) = B₂ x y
    rw [hφB]
    conv_rhs => rw [← hpq x, ← hpq y]
    have h1 : B₂ (p x) (q y) = 0 := (q y).2 (p x) (p x).2
    have h2 : B₂ (q x) (p y) = 0 := by rw [hB₂.eq]; exact (q x).2 (p y) (p y).2
    simp only [map_add, LinearMap.add_apply, h1, h2]
    ring
  · refine LinearMap.ext fun a => ?_
    change e (j₁ a, 0) = e (φ (p (j₂ a)), q (j₂ a))
    have hp : p (j₂ a) = ⟨j₂ a, LinearMap.mem_range_self j₂ a⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hKU _
    have hq : q (j₂ a) = 0 :=
      (Submodule.projectionOnto_apply_eq_zero_iff hKU.symm).2 (LinearMap.mem_range_self j₂ a)
    rw [hp, hq, hφ]
  · intro x y hy
    have hyU : y ∈ U := by
      rintro _ ⟨a, rfl⟩
      exact hy a
    have hp : p y = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hKU).2 hyU
    have hq : q y = ⟨y, hyU⟩ := Submodule.projectionOnto_apply_of_mem_left hKU.symm hyU
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he, hB₀]
    change B₁ x (φ (p y)) + B₂ ((0 : U) : V₂) (q y : V₂) = 0
    rw [hp]
    simp

end Gluing

/-- A linear map pulling the inner product back to a positive definite form is injective. -/
theorem injective_of_inner_eq {V : Type v} [AddCommGroup V] [Module ℝ V]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : LinearMap.BilinForm ℝ V} (hpos : ∀ x, x ≠ 0 → 0 < B x x) {e : V →ₗ[ℝ] E}
    (he : ∀ x y, ⟪e x, e y⟫ = B x y) : Function.Injective e := by
  refine (injective_iff_map_eq_zero e).2 fun x hx => ?_
  by_contra h
  have := hpos x h
  rw [← he, hx, inner_zero_left] at this
  exact lt_irrefl _ this

/-- **Isometric gluing.** Two finite-dimensional real vector spaces `V`, `V'` with positive
definite symmetric bilinear forms `β`, `β'`, and linear maps `φ : S → V`, `φ' : S → V'` along
which the forms agree, embed injectively and isometrically into one Euclidean space
`ℝᴺ` (indexed by `ULift (Fin N)`) so that the two embeddings agree on `S`. -/
theorem exists_isometric_gluing {S V V' : Type*} [AddCommGroup S] [Module ℝ S]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
    (β : LinearMap.BilinForm ℝ V) (hβ : β.IsSymm) (hβpos : ∀ x, x ≠ 0 → 0 < β x x)
    (β' : LinearMap.BilinForm ℝ V') (hβ' : β'.IsSymm) (hβ'pos : ∀ x, x ≠ 0 → 0 < β' x x)
    (φ : S →ₗ[ℝ] V) (φ' : S →ₗ[ℝ] V')
    (hφ : ∀ s t, β (φ s) (φ t) = β' (φ' s) (φ' t)) :
    ∃ (N : ℕ) (emb : V →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N)))
      (emb' : V' →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N))),
      Function.Injective emb ∧ Function.Injective emb' ∧
      (∀ x y, ⟪emb x, emb y⟫ = β x y) ∧ (∀ x y, ⟪emb' x, emb' y⟫ = β' x y) ∧
      emb ∘ₗ φ = emb' ∘ₗ φ' := by
  obtain ⟨N, e, e', he, he', hcomp, -⟩ :=
    exists_euclidean_gluing.{_, _, _, w} β hβ hβpos β' hβ' hβ'pos φ φ' hφ
  exact ⟨N, e, e', injective_of_inner_eq hβpos he, injective_of_inner_eq hβ'pos he', he, he',
    hcomp⟩

end Langlands.LinearAlgebra
