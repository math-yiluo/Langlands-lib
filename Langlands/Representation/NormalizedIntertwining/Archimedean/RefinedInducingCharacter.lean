import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.Geometric.FlattenedLevi
import Langlands.Representation.Parabolic.FlattenedJacquetComparisonProof
import Langlands.Group.GL.BlockDeterminant

/-! # Inducing characters and unipotent radicals in stages -/

noncomputable section

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric Langlands.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N) (C : BlockRefinement B)

private theorem blockHalfExponent_flatten (i : Fin B.length) (j : Fin (C i).length) :
    blockHalfExponent (B.flatten C).size (B.flattenBlockEquiv C ⟨i, j⟩) =
      blockHalfExponent B.size i + blockHalfExponent (C i).size j := by
  let a : Fin ((C i).size j) := ⟨0, (C i).positive j⟩
  have h := congrArg Fin.val (B.index_index_eq_flatten C ⟨i, j⟩ a)
  simp only [index_val, Fin.val_cast] at h
  have hs : RealLeviChart.start (B.flatten C).size (B.flattenBlockEquiv C ⟨i, j⟩) =
      RealLeviChart.start B.size i + RealLeviChart.start (C i).size j := by omega
  rw [blockHalfExponent_eq_rank, blockHalfExponent_eq_rank, blockHalfExponent_eq_rank,
    (B.flatten C).sum_eq, B.sum_eq, (C i).sum_eq, B.flatten_size_flattenBlockEquiv, hs]
  push_cast
  ring

private theorem detCharacter_leviEmbedding {n : ℕ} (D : BlockShape n) (z : ℂ) (m : D.Levi F) :
    detCharacter F n z (D.leviEmbedding F m) = ∏ j, detCharacter F (D.size j) z (m j) := by
  have h := determinant_blockParabolic D (D.leviInParabolic F m)
  simp only [BlockShape.leviInParabolic_val, BlockShape.leviProjection_section] at h
  have hn : normalizedDeterminantAbs F n (D.leviEmbedding F m) =
      ∏ j, normalizedDeterminantAbs F (D.size j) (m j) := by
    change normalizedAbsUnits F (determinant (D.leviEmbedding F m)) =
      ∏ j, normalizedAbsUnits F (determinant (m j))
    rw [h, map_prod]
  simp only [detCharacter, hn, Units.coe_prod, NNReal.coe_prod]
  exact ofReal_prod_cpow _ _ (fun j => NNReal.coe_nonneg _) z

private theorem detCharacter_add {n : ℕ} (g : Langlands.GeneralLinear n F) (z w : ℂ) :
    detCharacter F n (z + w) g = detCharacter F n z g * detCharacter F n w g := by
  unfold detCharacter
  exact Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (Units.ne_zero _)))

private theorem detCharacter_sizeTransport {a b : ℕ} (h : a = b)
    (g : Langlands.GeneralLinear a F) (z : ℂ) :
    detCharacter F b z (reindex (finCongr h) g) = detCharacter F a z g := by
  subst b
  rfl

/-- The inducing character of the flattened shape is the product of the outer
character and the inner characters on the nested Levi. -/
theorem inducingCharacter_flatten (s : Fin B.length → ℂ) (v : ∀ i, Fin (C i).length → ℝ)
    (m : (B.flatten C).Levi F) :
    inducingCharacter (B.flatten C) (refinedParameter B C v s) m =
      inducingCharacter B s (fun i => (C i).leviEmbedding F (flattenedLeviProductEquiv F B C m i)) *
        ∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ))
          (flattenedLeviProductEquiv F B C m i) := by
  simp only [inducingCharacter_eq_prodFun, prodFun]
  rw [← Finset.prod_mul_distrib]
  let e := B.flattenBlockEquiv C
  let D := B.flatten C
  let f (k : Fin D.length) :=
    detCharacter F (D.size k) (refinedParameter B C v s k + (blockHalfExponent D.size k : ℂ)) (m k)
  change (∏ k, f k) = _
  rw [← Fintype.prod_equiv e (fun q => f (e q)) f (fun _ => rfl), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [detCharacter_leviEmbedding, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : refinedParameter B C v s (e ⟨i, j⟩) = s i + (v i j : ℂ) := by
    change s (e.symm (e ⟨i, j⟩)).1 + (v (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 : ℂ) = _
    rw [e.symm_apply_apply]
  dsimp only [f]
  rw [he]
  simp only [D, e, blockHalfExponent_flatten, Complex.ofReal_add]
  rw [flattenedLeviProductEquiv_apply, detCharacter_sizeTransport, detCharacter_sizeTransport]
  rw [← detCharacter_add]
  congr 1
  ring

/-- Taking the flattened slice divides the outer slice on the nested Levi by the
product of the inner inducing characters. -/
theorem slice_flatten (s : Fin B.length → ℂ) (v : ∀ i, Fin (C i).length → ℝ)
    (f : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F)
    (m : (B.flatten C).Levi F) :
    slice (B.flatten C) (refinedParameter B C v s) f g m =
      (∏ i, inducingCharacter (C i) (fun j => (v i j : ℂ))
        (flattenedLeviProductEquiv F B C m i))⁻¹ *
      slice B s f g (fun i => (C i).leviEmbedding F (flattenedLeviProductEquiv F B C m i)) := by
  unfold slice
  have he : B.leviEmbedding F (fun i => (C i).leviEmbedding F
      (flattenedLeviProductEquiv F B C m i)) = (B.flatten C).leviEmbedding F m :=
    flattenedLeviEquiv_embedding F B C m
  rw [inducingCharacter_flatten, he, mul_inv]
  ring

/-- The unipotent radical of the coarser parabolic lies in the flattened radical. -/
theorem unipotentSubgroup_le_flatten :
    B.unipotentSubgroup F ≤ (B.flatten C).unipotentSubgroup F := by
  intro u hu
  rw [← Parabolic.flattenedUnipotentComparison F N B C]
  change u ∈ Parabolic.leviPreimage F B (refinedUnipotent F B C)
  have hp := ((B.mem_unipotentSubgroup_iff F u).mp hu).1
  refine (Parabolic.mem_leviPreimage_iff F B _ u).mpr ⟨hp, ?_⟩
  have h : B.leviProjection F ⟨u, hp⟩ = 1 := by
    funext i
    apply Units.ext
    ext a b
    rw [B.leviProjection_apply]
    exact ((B.mem_unipotentSubgroup_iff F u).mp hu).2 i a b
  rw [h]
  exact Subgroup.one_mem _

/-- The flattened radical factors as an outer unipotent and block-diagonal inner
unipotents. -/
theorem exists_mul_leviEmbedding_of_mem_flatten_unipotent {u : Langlands.GeneralLinear N F}
    (hu : u ∈ (B.flatten C).unipotentSubgroup F) :
    ∃ (u₀ : B.unipotentSubgroup F) (m : B.Levi F),
      (∀ i, m i ∈ (C i).unipotentSubgroup F) ∧ u = u₀.val * B.leviEmbedding F m := by
  rw [← Parabolic.flattenedUnipotentComparison F N B C] at hu
  obtain ⟨hp, hm⟩ := (Parabolic.mem_leviPreimage_iff F B (refinedUnipotent F B C) u).mp hu
  obtain ⟨u₀, hu₀, h⟩ := eq_unipotent_mul_leviEmbedding (⟨u, hp⟩ : B.parabolic F)
  exact ⟨⟨u₀, hu₀⟩, B.leviProjection F ⟨u, hp⟩, (mem_refinedUnipotent F B C _).mp hm, h⟩

end Langlands.NormalizedIntertwining.Archimedean
