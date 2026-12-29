import Langlands.Stabilization.Local.TwistedSupport

/-! # Localizing finite orbital support by semisimple class -/

namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

theorem twistedSupport : TwistedSupportStatement := by
  intro exc F _ _ _ _ _ M Y _ _ _ A
  have fibres (y : Y) (s : rationalPoints M.G) (hs : TwistedSemisimple M.α s) :
      s ∈ semisimpleFibre (M := M) A.P y ↔ A.P.value s ∈ ({y} : Set Y) :=
    ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  have single (y : Y) : sourceOver M (semisimpleFibre (M := M) A.P y) =
      supportedOn M.tests A.index {y} := by
    rw [sourceOver_eq M A.P A.jordan (A.reps y) (fibres y),
      (sourceTests M.d A.P).supported_eq_sum (Set.finite_singleton y)]
    unfold supportedOn geometric
    rw [iSup_subtype]
    rfl
  refine ⟨?_, single, ?_⟩
  · have ho := geom_eq_iSup (rationalTwist M.α) id (sourceTests M.d A.P) A.P.value
      (fun _ => rfl) A.P.invariant (fun y => A.jordan.finiteOrbits (A.reps y) (fibres y))
    refine ho.trans ?_
    unfold supportedOn geometric
    rw [iSup_subtype]
    simp
    rfl
  · intro t f
    simp_rw [single]
    exact (exc M.tests A.index).2 _ _

end Langlands.Stabilization.Local.Twisted
