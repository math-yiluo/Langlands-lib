import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CyclicGaloisCoverCompactEulerTwistProof
import Langlands.Correspondence.Laumon.GaloisCoverBoundaryModuleProof
import Langlands.Correspondence.Laumon.GaloisCoverInductionProof
import Langlands.Correspondence.Laumon.TorsionEulerPoincareReduction
import Langlands.Correspondence.Laumon.TorsionFinitePushforwardProof
import Langlands.Correspondence.Laumon.TorsionPrimeToCharGaloisCoverReduction

/-!
# The Grothendieck–Ogg–Shafarevich formula with finite coefficients

This module proves `TorsionEulerPoincareStatement` (module
`Langlands.Correspondence.Laumon.EulerPoincare`), the Grothendieck–Ogg–Shafarevich formula for a
finite locally constant sheaf of modules over a finite field `Λ` on a nonempty open `U` of a
proper smooth integral curve over a finite field `k` of characteristic different from that of `Λ`
(Raynaud 1965, §3, Théorème 1, proved in §4).

It follows Raynaud's proof through results of the Library:

* `torsionEulerPoincareReduction` derives the statement from the finite direct image step
  `TorsionFinitePushforwardStatement` (Raynaud, §4, Lemme 1), proved as
  `torsionFinitePushforward`, and the prime-to-`ℓ` Galois cover step
  `TorsionPrimeToCharGaloisCoverStatement` (Raynaud, §4, Lemme 2 and the end of the proof);
* `torsionPrimeToCharGaloisCoverReduction` derives the second step from the first, the
  induction step `galoisCoverInduction`, the twist invariance `cyclicGaloisCoverCompactEulerTwist`
  for cyclic covers of order prime to `ℓ`, and the description `galoisCoverBoundaryModule` of the
  local Galois modules of the sheaf attached to a representation of the group of a Galois cover.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The Grothendieck–Ogg–Shafarevich formula with finite coefficients** (Raynaud 1965,
Théorème 1). `torsionEulerPoincareReduction` applied to `torsionFinitePushforward` and to the
prime-to-`ℓ` Galois cover step, which `torsionPrimeToCharGaloisCoverReduction` obtains from
`torsionFinitePushforward`, `galoisCoverInduction`, `cyclicGaloisCoverCompactEulerTwist` and
`galoisCoverBoundaryModule`. -/
theorem torsionEulerPoincare : TorsionEulerPoincareStatement.{u} :=
  torsionEulerPoincareReduction torsionFinitePushforward
    (torsionPrimeToCharGaloisCoverReduction torsionFinitePushforward galoisCoverInduction
      cyclicGaloisCoverCompactEulerTwist galoisCoverBoundaryModule)

end Langlands.Henniart.Laumon
