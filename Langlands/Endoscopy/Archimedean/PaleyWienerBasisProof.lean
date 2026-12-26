import Langlands.Endoscopy.Archimedean.PaleyWienerBasis
import Langlands.Endoscopy.Archimedean.PaleyWienerChangeProof

/-! # Uniform matrix estimates for orthogonal bases of elliptic distributions -/

noncomputable section
open scoped NNReal InnerProductSpace

namespace Langlands.Endoscopy.Archimedean.PW
namespace Blocks.Coordinates

variable {X V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {D : Blocks X V} (a : D.Coordinates I) (b : D.Coordinates J)

theorem inner_eq (i : I) (v : V) :
    ⟪a.basis i, v⟫_ℂ = ⟪a.basis i, a.basis i⟫_ℂ * a.basis.repr v i := by
  classical
  have h : innerₛₗ ℂ (a.basis i) = ⟪a.basis i, a.basis i⟫_ℂ • a.basis.coord i := by
    apply a.basis.ext
    intro k
    change ⟪a.basis i, a.basis k⟫_ℂ = ⟪a.basis i, a.basis i⟫_ℂ * a.basis.repr (a.basis k) i
    rw [Module.Basis.repr_self_apply]
    by_cases e : k = i
    · simp [e]
    · simp [e, a.perp i k (Ne.symm e)]
  exact DFunLike.congr_fun h v

/-- Cauchy–Schwarz bounds each coordinate by the ratio of the two norms. -/
theorem repr_le (i : I) (v : V) : ‖a.basis.repr v i‖ ≤ ‖v‖ / ‖a.basis i‖ := by
  have hp : 0 < ‖a.basis i‖ := norm_pos_iff.mpr (a.basis.ne_zero i)
  have h := norm_inner_le_norm (𝕜 := ℂ) (a.basis i) v
  rw [a.inner_eq i v, norm_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_pos hp, sq, mul_assoc] at h
  rw [le_div_iff₀ hp, mul_comm]
  exact le_of_mul_le_mul_left h hp

/-- Only finitely many ratios occur, even for infinite bases. -/
theorem uniform_bound : ∃ C : ℝ≥0, ∀ j i, ‖a.basis.repr (b.basis j) i‖ ≤ C := by
  obtain ⟨C,hC⟩ := (Set.Finite.image2 (· / ·) b.lengths a.lengths).bddAbove
  exact ⟨⟨max C 0, le_max_right _ _⟩, fun j i =>
    (a.repr_le i (b.basis j)).trans <| le_trans
      (hC ⟨_, ⟨j,rfl⟩, _, ⟨i,rfl⟩, rfl⟩) (le_max_left _ _)⟩

theorem label_eq (j : J) (i : I) (hi : i ∈ (a.basis.repr (b.basis j)).support) :
    a.label i = b.label j := by
  by_contra hn
  have h := D.perp _ _ hn _ (a.mem i) _ (b.mem j)
  rw [a.inner_eq] at h
  exact (mul_ne_zero (inner_self_ne_zero.mpr (a.basis.ne_zero i))
    (Finsupp.mem_support_iff.mp hi)) h

/-- Any finite collection of indices in one block has cardinality bounded by
its dimension, since the corresponding vectors are linearly independent. -/
theorem card_le (s : Finset I) (x : X) (hs : ∀ i ∈ s, a.label i = x) :
    s.card ≤ D.width := by
  let _ := D.finite x
  let v : ↥s → D.subspace x := fun i => ⟨a.basis i, by rw [← hs i i.property]; exact a.mem i⟩
  have hi : LinearIndependent ℂ v := LinearIndependent.of_comp (D.subspace x).subtype
    (a.basis.linearIndependent.comp (fun i : s => i.val) Subtype.val_injective)
  simpa using hi.fintype_card_le_finrank.trans (D.rank_le x)

/-- Write each new basis vector in the old basis. The resulting row matrix
acts by keeping evaluation on the full vector space unchanged. -/
theorem exists_rows : ∃ A : Rows a.data b.data, ∀ f,
    b.extend (A.raw f) = a.extend f := by
  obtain ⟨C,hC⟩ := a.uniform_bound b
  let A : Rows a.data b.data :=
    { row := fun j => (a.basis.repr (b.basis j)).support
      coeff := fun j i => a.basis.repr (b.basis j) i
      dim_eq := fun _ _ _ => rfl
      size_eq := fun j i hi => congrArg D.size (a.label_eq b j i hi)
      width := D.width
      bound := C
      card_le := fun j => a.card_le _ (b.label j) (a.label_eq b j)
      norm_le := fun j i _ => hC j i }
  refine ⟨A, fun f => ?_⟩
  apply b.basis.ext
  intro j
  unfold extend
  erw [Module.Basis.constr_basis, Module.Basis.constr_apply]
  exact Finset.sum_coe_sort (M := Parameter D.dim → ℂ) (a.basis.repr (b.basis j)).support
    (fun i => a.basis.repr (b.basis j) i • f i)

theorem extend_injective : Function.Injective a.extend :=
  (a.basis.constr ℂ (M' := Parameter D.dim → ℂ)).injective

end Blocks.Coordinates

theorem paleyWienerBasis : PaleyWienerBasisStatement := by
  intro X V I J _ _ D a b
  obtain ⟨A,hA⟩ := a.exists_rows b
  obtain ⟨B,hB⟩ := b.exists_rows a
  have hab : Function.LeftInverse B.raw A.raw := fun f =>
    a.extend_injective ((hB _).trans (hA f))
  have hba : Function.RightInverse B.raw A.raw := fun f =>
    b.extend_injective ((hA _).trans (hB f))
  obtain ⟨e,he,_⟩ := (paleyWienerChange a.data b.data A B hab hba).2
  exact ⟨e, fun f => (congrArg b.extend (he f)).trans (hA _)⟩

end Langlands.Endoscopy.Archimedean.PW
