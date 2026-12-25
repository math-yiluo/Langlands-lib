import Langlands.Stabilization.Local.Weighted.LocalRowsStatement
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.Weighted.EquivariantProof

/-! # The invariant row in compact representatives -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.Weighted

attribute [local instance] twistedPointTotallyDisconnected

/-- The character is trivial for an inner local triplet, and agreement with
the invariant row in measure coordinates is decided on compact
representatives (MW II.1.6 and II.1.9). -/
theorem localRowsLaws : LocalRowsLaws := by
  intro F _ _ _ _ _ X
  constructor
  · intro t h
    rw [← t.agrees, h.2.2, map_one]
  intro M L I
  have extRow : I.integral.comp (sourceGeom M).subtype = I.row :=
    I.row.exists_extend.choose_spec
  have he (T : sourceGeom M) : I.integral T.val = I.row T :=
    LinearMap.congr_fun extRow T
  refine ⟨he, fun U => ?_⟩
  have eval (T : sourceGeom M) (f : X.tests.Test) :
      I.integral T.val (X.tests.classOf f) = I.J T f - ∑ l, I.lower l T (I.φ l f) := by
    rw [he]
    exact (equivariantLaws _ _ _ _ (sourceChart X) (sourceGeom M) I.Λ
      (fun l => (sourceChart (I.levis l).Y).almost) I.J I.φ I.lower I.descends).1 T f
  rw [((sourceStabilityLaws M X).2.2 _ U).1]
  constructor
  · intro h T f
    rw [h _ T.property, eval]
  · intro h T ht
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
    exact (h ⟨T, ht⟩ f).trans (eval ⟨T, ht⟩ f).symm

end Langlands.Stabilization.Local.Weighted
