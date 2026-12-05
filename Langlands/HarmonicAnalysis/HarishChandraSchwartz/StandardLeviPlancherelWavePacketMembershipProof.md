# Source-normalized standard-Levi wave-packet Schwartz membership

Lean module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPlancherelWavePacketMembershipProof`,
namespace `Langlands.HarishChandraSchwartz`.

`standardLeviPlancherelWavePacketMembership` proves
`StandardLeviPlancherelWavePacketMembershipStatement` from
`StandardLeviPlancherelWavePacketSchwartz`. For every smooth orbit section
`q`, the statement asserts two things.

1. For every point `g` of `G(F)`, the weighted coefficient integrand
   `omega ↦ W omega * rationalInducedOrbitCoefficientMap ... q omega g` is
   integrable for the fixed orbit measure `dO`.
2. The wave packet `standardLeviPlancherelWavePacket ... rhoX q` lies in
   `schwartzSubmodule (rationalXi hKc hPK) (rationalHeight ρ)`.

The theorem has exactly the parameters of the statement, in the same order and
with the same binder kinds. The field `F : Type u` is any nonarchimedean local
field, of any characteristic. The group `G` is any affine, locally finite type,
connected reductive group over `F`. The representation carrier has its own
universe `uV`. The retained parameters are those of
`standardLeviPlancherelWavePacketSourceNormalized` (module
`StandardLeviPlancherelWavePacketSchwartzProof`): the relative-root reflection
and central split torus statements, the compact open `Ks` with its
factorizations and the forward and reverse continuations, the open convergence
and irreducibility loci, the unitary regularity `hreg`, the finite-index premise
`hindex`, the square integrability `hsq`, the packet compact `K` with its
Iwasawa pair, and the matrix representation `ρ`. No estimate, expansion or lift
is added as a hypothesis. The module reuses the local instances of the target
module for the intrinsic standard Levi, so the parameter types are those of the
statement.

## Proof

`StandardLeviPlancherelWavePacketSourceNormalizedStatement` is by definition the
conjunction of the membership statement and
`StandardLeviPlancherelWavePacketContinuityStatement` with the same data. The
proof is the first projection `.1` of
`standardLeviPlancherelWavePacketSourceNormalized` applied to the given
parameters. The page of that module describes the rank induction behind it.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered
as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`,
Proposition VI.3.1, printed p. 302: the wave packet of every smooth orbit
section is a Schwartz function. The integrability clause makes explicit that the
packet's defining integral converges at every point.
