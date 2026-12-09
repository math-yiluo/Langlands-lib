import Langlands.Group.GL.ParabolicQuotient
import Langlands.Group.GL.TriangularParabolic
import Langlands.LinearAlgebra.TriangularUnitary
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactRestriction

/-! # The compact picture of archimedean block induction -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

theorem exists_unipotent_mul_levi_mul_unitary (B : BlockShape N) (g : GeneralLinear N F) :
    ∃ (u : B.unipotentSubgroup F) (m : B.Levi F) (k : unitaryCompact F N),
      g = u.1 * B.leviEmbedding F m * k.1 := by
  obtain ⟨b, κ, hb, hbu, hκ, hg⟩ :=
    Langlands.LinearAlgebra.TriangularUnitary.exists_upperTriangular_mul_unitary g.val g.isUnit
  have hbp := B.mem_parabolic_of_isUpperTriangular hbu.unit hb
  rw [← SetLike.mem_coe, B.parabolic_eq_unipotent_mul_levi F] at hbp
  obtain ⟨u, hu, _, ⟨m, rfl⟩, hmul⟩ := hbp
  let k : unitaryCompact F N := ⟨Unitary.toUnits ⟨κ, hκ⟩, by exact hκ⟩
  refine ⟨⟨u, hu⟩, m, k, ?_⟩
  exact (Units.ext hg : g = hbu.unit * k.1).trans (congrArg (· * k.1) hmul.symm)

end Langlands.NormalizedIntertwining.Archimedean
