import Langlands.Group.GL.TriangularParabolic
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Unipotent radical, Levi and compact factorization

Every element of `GL_N(F)` is a product `u ι(m) k` of an element `u` of the unipotent radical
of the standard block parabolic, the block embedding of a Levi element `m` and an element `k`
of `K = unitaryCompact F N`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- Every element of the ambient group is the product of an element of the block
unipotent radical, a Levi element and a unitary element. -/
theorem exists_unipotent_mul_levi_mul_compact (g : Langlands.GeneralLinear N F) :
    ∃ (u : B.unipotentSubgroup F) (m : B.Levi F) (k : unitaryCompact F N),
      g = u.val * B.leviEmbedding F m * k.val := by
  obtain ⟨a, v, k, hk, hg⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact g
  let d : Langlands.GeneralLinear N F := Iwasawa.diagonalUnits a
  have hd : d ∈ B.parabolic F := B.mem_parabolic_of_isUpperTriangular d
    (Matrix.blockTriangular_diagonal _)
  have hv : v.val ∈ B.parabolic F := B.mem_parabolic_of_isUpperTriangular v.val v.2.1
  let p : B.parabolic F := ⟨d * v.val, (B.parabolic F).mul_mem hd hv⟩
  let u := B.unipotentPart F p
  let m := B.leviProjection F p
  have hsplit : u.val.val * B.leviEmbedding F m = p.val :=
    congrArg Subtype.val ((B.decomposition F).symm_apply_apply p)
  exact ⟨⟨u.val.val, ⟨u.val, u.2, rfl⟩⟩, m, ⟨k, hk⟩, hg.trans (congrArg (· * k) hsplit.symm)⟩

end Langlands.NormalizedIntertwining.Archimedean
