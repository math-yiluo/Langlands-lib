# Continuous synthesis of source-normalized standard-Levi wave packets

Lean module
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPlancherelWavePacketContinuityProof`,
namespace `Langlands.HarishChandraSchwartz`.

`standardLeviPlancherelWavePacketContinuity` proves
`StandardLeviPlancherelWavePacketContinuityStatement` from
`StandardLeviPlancherelWavePacketSchwartz`. The statement asserts that there is
a continuous complex-linear map

```text
synth : rationalInducedOrbitSectionSpace hG hi hν I hKc hPK π →L[ℂ]
  RationalSchwartzSpace hKc hPK ρ
```

such that, for every orbit section `q` and every point `g` of `G(F)`,
`synth q g` is the integral over the orbit, for the fixed orbit measure `dO`, of
`W omega` times the coefficient of the smooth section underlying `q` at
`omega` and `g`.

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
Iwasawa pair, and the matrix representation `ρ`. No estimate, expansion, lift or
continuity is added as a hypothesis. The module reuses the local instances of
the target module for the intrinsic standard Levi, so the parameter types are
those of the statement.

## Proof

`StandardLeviPlancherelWavePacketSourceNormalizedStatement` is by definition the
conjunction of `StandardLeviPlancherelWavePacketMembershipStatement` and the
continuity statement with the same data. The proof is the second projection `.2`
of `standardLeviPlancherelWavePacketSourceNormalized` applied to the given
parameters. The page of that module describes the rank induction behind it.

The continuity is for the existing section topology on
`rationalInducedOrbitSectionSpace`, as in the statement. Its comparison with the
finite-product tensor topology of the source is a different result, which this
module does not use or prove.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered
as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`,
Proposition VI.3.1, printed p. 302: the map from orbit sections to wave packets
is continuous. The Lean statement also records the complex linearity of that
integral map.
