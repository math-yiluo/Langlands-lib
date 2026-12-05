# Proper-face expansion and the all-rank standard-Levi packet theorem

Lean module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPacketProperFaceExpansionProof`,
namespace `Langlands.HarishChandraSchwartz`. The field `F : Type u` and the
representation carrier of `π` (universe `uV`) have independent universes. The
module adds no hypotheses: each theorem has only the parameters of the
proposition it proves.

## The proper-face input at a special vertex compact

`standardLeviPacketProperFaceExpansionAt_of_special` proves
`StandardLeviPacketProperFaceExpansionAt` (module `StandardLeviPacketRankAssembly`)
for a compact open subgroup `L` of `G(F)` with `IsSpecialVertexCompact ν hi L`,
compactness and the minimal-parabolic Iwasawa pair. Fix a proper face `I'`, a
standard cocharacter for it, a compatible split component and Weyl
representatives `R`.

1. `standardLeviIwasawaFactorsAt_and_weylRepresentatives_of_special` gives the
   literal minimal Iwasawa pair in every standard Levi at `L`.
   `standardLeviDynamicIwasawaAt_of_minimal` turns these into Iwasawa products
   for every dynamic parabolic of each standard Levi `J`, with the preimage
   `leviSchemeCompact L i ν J` of `L`. In particular this covers both opposite
   parabolics of the lower cocharacter in each output Levi.
2. For each Weyl index `w`, `WeakExpansion.lowerPacketDensityAtCompact`
   (module `RationalLowerPacketDensityExistenceProof`) applies with these
   products, the square integrability `hsq` of the inducing representation
   and its quotient Haar measure `mu`. It gives a `LowerDensityPackage` whose
   compact is `leviSchemeCompact L i ν (rootSet i ν I')`. These packages are
   chosen for all `w` together.
3. `WeakExpansion.weightedWeakExpansion` (module `RationalWeakExpansionProof`)
   proves `WeightedWeakExpansionStatement` for this family of lower packages and
   for the upper package `upperDensityAtPacketCompact`, which is the given
   density package with its compact changed to `L`.

The packages, their compact equalities and this expansion make up the
existential conclusion of `StandardLeviPacketProperFaceExpansionAt`. Hence `standardLeviPacketProperFaceExpansion`
proves `StandardLeviPacketProperFaceExpansionStatement`: it introduces the
statement's parameters and applies the theorem above.

## Induction on the relative root rank

`standardLeviPlancherelWavePacketAtRank` proves
`StandardLeviPlancherelWavePacketAtRankStatement rank` (module
`StandardLeviPacketRankInduction`) for every natural number `rank`, by strong
induction.

- If the relative root rank is zero, `standardLeviPlancherelWavePacketRankZero`
  gives the joint conclusion.
- Otherwise the proof packages the given compact `Ks`, both continuations, the
  convergence and irreducibility loci and the unitary regularity into a
  `DynamicInducedOrbit.DensityPackage`. It then applies
  `standardLeviPlancherelWavePacketSourceNormalized_of_specialCompact_weakBounds`
  (module `StandardLeviPacketSpecialAssembly`). Its common special compact is
  `hasSpecialPacketCompact` (module `RationalSpecialPacketCompact`), built from
  the connected reductive group, the maximal split torus and the generic
  cocharacter alone. At each special compact,
  `standardLeviPacketWeakBoundsAt_of_rankIH` (module
  `StandardLeviPacketRankAssembly`) gives the weak-term bounds from
  `standardLeviPacketProperFaceExpansion` and the joint conclusion at every
  smaller rank.

This is the induction of `standardLeviPlancherelWavePacketAtRank_of_properFaceExpansion`
in `StandardLeviPacketRankAssembly`. That theorem takes
`BruhatTitsAvailabilityStatement` and `StandardLeviPacketProperFaceExpansionStatement`
as hypotheses. Here `hasSpecialPacketCompact` replaces the first and
`standardLeviPacketProperFaceExpansion` proves the second, so the conclusion
holds at every rank with no further hypothesis. The packet compact `K` and the
continuation compact `Ks` stay separate throughout.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered
as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. The proof
of Proposition VI.3.1, printed pp. 302–305, uses induction on the semisimple
rank. On printed p. 304 it writes the weak constant term as a sum of lower-Levi
packets, using Proposition V.1.1 and Corollary V.2.3. The proper-face expansion
above is the formal counterpart of that step.
