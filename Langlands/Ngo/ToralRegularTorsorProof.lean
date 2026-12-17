import Langlands.Ngo.ToralRegularTorsor
import Langlands.Ngo.ToralWeylFreeProof
import Langlands.Ngo.ToralQuotientProof
import Langlands.Ngo.ToralDiscriminantProof
import Langlands.AlgebraicGeometry.AffineFreeLocusProof
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

set_option autoImplicit false
noncomputable section
open Langlands.AlgebraicGeometry.AffineFreeLocus
universe u v z
namespace Langlands.Ngo

/-- The left translation graphs split the self-pullback of the finite étale
surjection over the regular locus. -/
theorem toralRegularTorsorGraph : ToralRegularTorsorStatement.{u,v,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hk
  have : Finite P.weylGroup := (weylOrderUnit k ι X Y P b hk).1
  have : Module.Finite (toralInvariants k P) (toralAlgebra k X) := (toralCoverFinite k X ι Y P).1
  have hne := nonZeroDivisors.ne_zero (toralDiscriminant k ι X Y P b hk).1
  have hfix (w : P.weylGroup) (hw : w ≠ 1) := toralWeylFree k ι X Y P b hk w hw
  obtain ⟨hf, he, hs, hg, _⟩ := freeLocus.{u,max u v z,0}
    (toralInvariantAction k P) (rootDiscriminant k P) hne
    (toralInvariantAction_fixed k P) (fun w hw => by
      obtain ⟨i, hi⟩ := hfix w hw
      exact rootDiscriminant_mem_of_root_mem k P hi)
  exact ⟨inferInstance, hf, he, hs, hg⟩

end Langlands.Ngo
