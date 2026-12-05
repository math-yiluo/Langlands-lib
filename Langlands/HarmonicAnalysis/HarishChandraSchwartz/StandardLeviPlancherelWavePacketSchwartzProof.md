# Source-normalized standard-Levi wave-packet Schwartz membership and continuity

Lean module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPlancherelWavePacketSchwartzProof`,
namespace `Langlands.HarishChandraSchwartz`.

`standardLeviPlancherelWavePacketSourceNormalized` proves
`StandardLeviPlancherelWavePacketSourceNormalizedStatement` from
`StandardLeviPlancherelWavePacketSchwartz`. It is the conjunction of
`StandardLeviPlancherelWavePacketMembershipStatement` and
`StandardLeviPlancherelWavePacketContinuityStatement`. The theorem has exactly
the parameters of the statement, in the same order and with the same binder
kinds. The field `F : Type u` is any nonarchimedean local field, of any
characteristic. The group `G` is any affine, locally finite type, connected
reductive group over `F`, split or not. The representation carrier has its own
universe `uV`. The module reuses the local instances of the target module for
the intrinsic standard Levi, so the theorem's parameter types are those of the
statement.

The parameters retained without change include the following.

- The relative-root reflection and central split torus statements `hRefl` and
  `hCST`.
- The compact open `Ks` with its parabolic and opposite-parabolic
  factorizations, and the forward and reverse continuations `p` and `qrev`.
- The open convergence loci inside the full domains, the irreducibility locus,
  and the unitary regularity `hreg` of the inverse conditional scalar.
- The finite-index premise `hindex` on the split valuation image.
- The square integrability `hsq` for the quotient Haar measure `mu`.
- The packet compact `K` with its Iwasawa pair, and the matrix representation
  `ρ`.

No estimate, expansion, lift or continuity is added as a hypothesis.

## Proof

The theorem applies `standardLeviPlancherelWavePacketAtRank` (module
`StandardLeviPacketProperFaceExpansionProof`) at the rank `relativeRootRank i`
of the given torus, with the equality `rfl`. That theorem proves
`StandardLeviPlancherelWavePacketAtRankStatement` at every rank by strong
induction. The induction uses the following published results.

- `standardLeviPlancherelWavePacketRankZero` for rank zero.
- `hasSpecialPacketCompact` for a common special vertex compact.
- `WeakExpansion.lowerPacketDensityAtCompact` for the lower density packages at
  the compact intersections with the output Levis.
- `WeakExpansion.weightedWeakExpansion` for the weighted pointwise expansion of
  the weak constant term into lower packets.
- `standardLeviPacketWeakBoundsAt_of_rankIH` for the weak-term bounds from the
  smaller-rank conclusions.
- `standardLeviPlancherelWavePacketSourceNormalized_of_specialCompact_weakBounds`
  for the Schwartz membership and continuous synthesis from those bounds.

The continuity conclusion is continuity in the existing section topology on
`rationalInducedOrbitSectionSpace`, as in the statement. Its comparison with
the finite-product tensor topology of the source is a different result.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered
as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`,
Proposition VI.3.1 and its proof, printed pp. 302–305. The Lean proof follows
the rank induction of that proof, with the steps above.
