import Langlands.Stabilization.Local.Weighted.Expansions.LocalCoefficient
import Langlands.Stabilization.Local.Weighted.Expansions.SourceFibreProof
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpaceLawsProof

/-! # Transport to the local chart of a weighted transfer row -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Endoscopy.Weighted.OrbitalGerm

set_option maxHeartbeats 800000 in
/-- Identify both distribution fibres and transport the ambient tensors using
one power map for every lattice, compatibly with evaluation on tests. -/
theorem localCoefficient : LocalCoefficientStatement := by
  intro F _ _ _ _ _ X M L O e A D c Z laws H P N hN R
  have hf := sourceFibre.{0,0,0,0,0}
  have hs : sourceOver M O = geometricAt M.tests Z.p :=
    (hf.1 F Z.T Z.S Z.finite).1 M O Z.P Z.jordan Z.reps Z.support
  refine ⟨hs, ?_, ?_⟩
  · exact (hf.1 F D.T {c} (Set.finite_singleton c)).2 e.Y
      {s | TwistedSemisimple e.Y.θ s ∧ D.Q.value s = c} D.Q D.jordan (D.reps c)
        (fun s h => by simp [h])
  obtain ⟨g, hg, hspace⟩ := rationalSpaceLaws F H.I N hN
  refine ⟨g, hg, fun J => ?_⟩
  let u := (g.submoduleMap (rationalU F N H.S H.n J)).trans
    (LinearEquiv.ofEq _ _ (hspace H.S H.n J).1)
  refine ⟨changeFibre hs.symm (L.constant laws) u, fun x f => ?_⟩
  exact congrArg Subtype.val
    (hf.2 M.tests _ _ hs.symm X.tests.Q (L.constant laws) _ _ u x f)

end Langlands.Stabilization.Local.Weighted.Expansions
