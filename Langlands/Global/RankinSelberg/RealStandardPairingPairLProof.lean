import Langlands.Global.RankinSelberg.RealStandardPairingReduction
import Langlands.Global.RankinSelberg.RealStandardDualPairingProof
import Langlands.Global.RankinSelberg.RealStandardIntertwinerPairLProof

/-! # Pair `L`-factor denominators of paired real standard modules

This module proves the local pairing premise `RealStandardPairingPairLStatement` (module
`RealPlaceContragredientPremises`): if the `O(n)`-finite real standard modules of `ds` and `dds`
are irreducible and carry a nonzero invariant bilinear pairing, then `dds` and
`ds.map dualBlock` have pair `L`-factors with the same denominator against every list of real
blocks, in either slot.

The proof applies the reduction `realStandardPairingPairLReduction` to the duality theorem
`realStandardDualPairing` and the factor-invariance theorem `realStandardIntertwinerPairL`.
See the paired Markdown.
-/

namespace Langlands.Global.RankinSelbergGlobal

/-- **Local pairing premise.** Let `ds` and `dds` be lists of real blocks of total rank `n`
whose `O(n)`-finite real standard modules are irreducible and carry a nonzero invariant bilinear
pairing. Then, for every list `xs` of real blocks, the pair `L`-factors of `dds` and of
`ds.map dualBlock` against `xs` have the same denominator, in either slot. -/
theorem realStandardPairingPairL : RealStandardPairingPairLStatement :=
  realStandardPairingPairLReduction realStandardDualPairing realStandardIntertwinerPairL

end Langlands.Global.RankinSelbergGlobal
