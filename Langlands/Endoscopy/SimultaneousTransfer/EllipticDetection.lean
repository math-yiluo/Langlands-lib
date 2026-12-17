import Langlands.Endoscopy.SimultaneousTransfer.Elliptic

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- Finite inversion of the regular rows detects the kernel on cuspidal classes. -/
theorem ellipticDetection : EllipticDetectionStatement.{u,v,w} := by
  intro D m hinv T hT x hc hx
  obtain ⟨f, rfl⟩ := D.source.kernel.mkQ_surjective x
  change T (D.source.classOf f) = 0 at hx
  have hrow (j : D.Regular m) : D.regularRow m j f = 0 := by
    calc
      D.regularRow m j f = D.regularEval m j (T (D.source.classOf f)) := (hT j.1 f j.2).symm
      _ = 0 := by
        rw [hx]
        exact map_zero ((D.stable (D.top j.1)).eval j.2.val)
  obtain ⟨S, hdetect, hinverse⟩ := hinv.exists_detecting
  apply hdetect f hc
  intro i hi
  obtain ⟨c, hformula⟩ := hinverse i hi
  rw [hformula f, Finsupp.sum]
  exact Finset.sum_eq_zero fun j _ => by rw [hrow j, mul_zero]

end Langlands.Endoscopy.SimultaneousTransfer
