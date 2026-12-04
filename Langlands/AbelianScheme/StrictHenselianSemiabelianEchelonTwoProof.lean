import Langlands.AbelianScheme.StrictHenselianSemiabelianEchelonTwoReduction
import Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof
import Langlands.AbelianScheme.Tate.InvariantRationalPairingProof
import Langlands.AbelianScheme.StrictHenselianToricPartRankReduction
import Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationProof
import Langlands.AbelianScheme.SplitSemiabelianTateRankProof

/-! # Inertia of echelon two from semiabelian reduction -/

universe u

namespace Langlands.AbelianScheme

/-- Grothendieck's Galois criterion of semistable reduction in the direction (i) ⇒ (iv),
SGA 7 I, Exposé IX, Proposition 3.5, over a strictly Henselian discrete valuation ring: if the
Néron model of an abelian variety has geometric semiabelian reduction, then the fundamental
group of the generic point acts on the rational `ℓ`-adic Tate module unipotently of echelon
two. -/
theorem strictHenselianSemiabelianEchelonTwo :
    StrictHenselianSemiabelianEchelonTwoStatement.{u} :=
  strictHenselianSemiabelianEchelonTwoReduction strictHenselianInertiaInvariantTate
    Tate.PrimeAdic.invariantRationalPairing
    (strictHenselianToricPartRankReduction strictHenselianToricKernelAugmentation)
    splitSemiabelianTateRank

end Langlands.AbelianScheme
