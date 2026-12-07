import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWeightBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics

/-!
# The flat weight of a block shape

For a block shape `B` of `N`, the sums over the coordinates of each block of the Gram-determinant
logarithms of the Borel subgroup form a flat weight of `B`. Its weight of exponent `t` is the
Borel weight of the refined exponent `t̃_p = t_{block of p}`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- The block logarithmic weight `L_i = ∑_{p ∈ block i} L̃_p`, a sum of Gram-determinant
logarithms of the Borel subgroup. -/
def blockLogWeight (B : BlockShape N) (i : Fin B.length) (g : Langlands.GeneralLinear N F) : ℝ :=
  ∑ q : Fin (B.size i), BorelFlatWeight.logWeight (B.index i q) g

theorem smooth_blockLogWeight (B : BlockShape N) (i : Fin B.length) :
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℝ) ∞ (blockLogWeight (F := F) B i) :=
  contMDiff_finsetSum fun _ _ => BorelFlatWeight.smooth_logWeight _

/-- The block logarithmic weight at `u m k` is `log |det m_i|_F`. -/
theorem blockLogWeight_iwasawa (B : BlockShape N) (i : Fin B.length) (u : B.unipotentSubgroup F)
    (m : B.Levi F) (k : unitaryCompact F N) :
    blockLogWeight B i (u.val * B.leviEmbedding F m * k.val) =
      Real.log (((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
  obtain ⟨d, v, k', hv, hk', hm, hdet⟩ := exists_blockIwasawa B m
  set a := blockDiagonalUnits B d with ha
  have hu : u.val ∈ upperUnipotent N F := B.unipotentSubgroup_le_upperUnipotent u.2
  have hconj := diagonalUnits_conj_mem_upperUnipotent a⁻¹ hu
  have he : u.val * B.leviEmbedding F m * k.val =
      Iwasawa.diagonalUnits a * ((Iwasawa.diagonalUnits a⁻¹ * u.val *
        (Iwasawa.diagonalUnits a⁻¹)⁻¹) * v) * (k' * k.val) := by
    rw [hm, map_inv]
    group
  rw [he]
  have hw := fun l => logWeight_diagonalUnits_mul a ((upperUnipotent N F).mul_mem hconj hv)
    ((unitaryCompact F N).mul_mem hk' k.2) l
  simp only [blockLogWeight, hw]
  have hidx : ∀ q, a (B.index i q) = d i q := blockDiagonalUnits_index B d i
  simp only [hidx]
  rw [← Finset.mul_sum, ← Real.log_prod (fun q _ => (norm_pos_iff.mpr (d i q).ne_zero).ne'),
    ← hdet i, normalizedDeterminantAbs_apply]
  rw [Real.log_pow]

variable (F) in
/-- The flat weight of a block shape, from the Gram determinants of the Borel subgroup. -/
def blockFlatWeight (B : BlockShape N) : FlatWeight F B where
  L := blockLogWeight B
  smooth := smooth_blockLogWeight B
  iwasawa := blockLogWeight_iwasawa B

/-- The block flat weight of exponent `t` is the Borel flat weight of the refined exponent. -/
theorem blockFlatWeight_toFun (B : BlockShape N) (t : Fin B.length → ℂ) :
    (blockFlatWeight F B).toFun t =
      (borelFlatWeight (F := F) (N := N)).toFun (singletonParameter B t) := by
  funext g
  simp only [FlatWeight.toFun, blockFlatWeight, borelFlatWeight, blockLogWeight,
    singletonParameter]
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  have hs := Fintype.sum_sigma
    (fun x : B.Index => t x.1 * (BorelFlatWeight.logWeight (B.index x.1 x.2) g : ℂ))
  simp only at hs
  rw [← hs]
  refine Fintype.sum_equiv B.indexEquiv _ _ fun x => ?_
  change t x.1 * _ = t (B.indexEquiv.symm (B.indexEquiv x)).1 * _
  rw [Equiv.symm_apply_apply]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
