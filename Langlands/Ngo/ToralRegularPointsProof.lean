import Langlands.Ngo.ToralRegularPoints
import Langlands.Ngo.ToralWeylAction
import Langlands.Ngo.ToralWeylFreeProof
import Langlands.Ngo.ToralQuotientProof
import Langlands.AlgebraicGeometry.AffineFreeLocusProof
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

set_option autoImplicit false
noncomputable section
open Langlands.AlgebraicGeometry.AffineFreeLocus
universe u v w z t
namespace Langlands.Ngo

/-- Over a separably closed field every regular point has lifts, and the Weyl group
acts simply transitively on them by right precomposition. -/
theorem toralRegularPoints : ToralRegularPointsStatement.{u,v,w,z,t} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hk K _ _ _ a ha
  have : Finite P.weylGroup := (weylOrderUnit k ι X Y P b hk).1
  have : Module.Finite (toralInvariants k P) (toralAlgebra k X) := toralAlgebra_finite k X ι Y P
  have hne : rootDiscriminant k P ≠ 0 := fun hd => ha (hd ▸ map_zero a)
  obtain ⟨_, _, _, _, hpoints⟩ := freeLocus.{max u w,max v w z,t}
    (toralInvariantAction k P) (rootDiscriminant k P) hne
    (toralInvariantAction_fixed k P) (fun w hw => by
      obtain ⟨i, hi⟩ := toralWeylFree k ι X Y P b hk w hw
      exact rootDiscriminant_mem_of_root_mem k P hi)
  obtain ⟨⟨x, hx⟩, htrans⟩ := hpoints a.toRingHom ha
  constructor
  · let y : toralAlgebra k X →ₐ[k] K := { x with
      commutes' := fun r => (RingHom.congr_fun hx (algebraMap k (toralInvariants k P) r)).trans
        (a.commutes r) }
    exact ⟨y, AlgHom.ext (fun r => RingHom.congr_fun hx r)⟩
  · intro y z hy hz
    obtain ⟨w, hw, hu⟩ := htrans y.toRingHom z.toRingHom (congrArg AlgHom.toRingHom hy)
      (congrArg AlgHom.toRingHom hz)
    refine ⟨w⁻¹, AlgHom.ext (fun r => RingHom.congr_fun hw r), ?_⟩
    intro v hv
    apply inv_injective
    rw [inv_inv]
    apply hu
    rw [inv_inv]
    exact congrArg AlgHom.toRingHom hv

end Langlands.Ngo
