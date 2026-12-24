import Langlands.Endoscopy.Rigid.InnerTwistStatement

namespace Langlands.Endoscopy.Rigid

open scoped _root_.CategoryTheory.MonObj

universe u

/-- For an automorphism `(f, g)` of `(ψ, z)`, the point `ψ(g)` is Galois-fixed and
`f` acts on `K`-points by conjugation by `ψ(g)` (Kaletha, Fact 5.1). -/
theorem rigidInnerTwistAutomorphism : RigidInnerTwistAutomorphismStatement.{u} := by
  intro F K _ _ _ _ _ W G Z z t e
  constructor
  · intro σ
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    have hz := e.cocycle_eq w
    rw [smul_inv', eq_mul_inv_iff_mul_eq] at hz
    have ht := t.twist w (W.proj w • e.element)
    rw [inv_smul_smul, hz, mul_inv_cancel_right] at ht
    apply (isoPoints t.iso).symm.injective
    rw [ht, MulEquiv.symm_apply_apply]
  · intro y
    obtain ⟨x, rfl⟩ := (isoPoints t.iso).surjective y
    rw [← e.comm, map_mul, map_mul, map_inv]

end Langlands.Endoscopy.Rigid
