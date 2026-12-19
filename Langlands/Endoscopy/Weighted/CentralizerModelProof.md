# Proof of the good position of the connected centralizer

`Langlands.Endoscopy.Weighted.centralizerModel` proves
`CentralizerModelStatement` (see [CentralizerModel](CentralizerModel.md)):
every prime-to-\(p\) point \(\eta\) of the twisted hyperspecial Levi coset
of a `TwistedLeviModel` admits a `CentralizerModel`, that is, a maximal torus
\(T^*\) of the connected centralizer \(D=G_\eta\) inside \(M\) and a reductive
integral model of \(D\) with integral points \(K\cap D(F)\) to which an
integral model of \(T^*\) maps. This is the good position of \(G_\eta\)
asserted in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.3, p. 142.

## Proof

The theorem is the application of
`centralizerModelReduction : CentralizerModelReductionStatement` (module
[CentralizerModelReductionProof](CentralizerModelReductionProof.md)) to proofs
of its three hypotheses, all of them in the Library:

- `IntegralFixedStatement` (reductive integral model of the neutral fixed
  group of a prime-to-\(p\) automorphism, and fixed hyperspecial cosets;
  Waldspurger, Lemma 5.7(i)). It is obtained as
  `integralFixedReduction finiteFixedReductive integralFixedCoset`, where
  - `integralFixedReduction : IntegralFixedReductionStatement` (module
    [IntegralFixedReductionProof](IntegralFixedReductionProof.md)) derives
    `IntegralFixedStatement` from `FiniteFixedReductiveStatement` and
    `IntegralFixedCosetStatement`;
  - `Langlands.Geometry.Building.finiteFixedReductive :
    FiniteFixedReductiveStatement` (module
    [FiniteFixedReductiveProof](../../Geometry/Building/TameDescent/FiniteFixedReductiveProof.md))
    is the reductivity of the neutral fixed group of a finite group of
    order invertible in the field acting on a connected reductive group;
  - `integralFixedCoset : IntegralFixedCosetStatement` (module
    [IntegralFixedCosetProof](IntegralFixedCosetProof.md)) is the
    fixed-coset assertion;
- `FixedLeviCentralizerStatement` (the connected fixed group of a stable
  Levi subgroup is the centralizer of a split torus in the connected fixed
  group of the ambient group), proved by `fixedLeviCentralizer` in
  [FixedLeviCentralizerProof](FixedLeviCentralizerProof.md);
- `Langlands.Geometry.Building.ReductiveModelTorusStatement` (a reductive
  model over \(\mathcal O_F\) contains a torus whose generic fibre is a
  maximal torus containing a maximal split torus), proved by
  `Langlands.Geometry.Building.reductiveModelTorus` in
  [ReductiveModelTorusProof](../../Geometry/Building/ReductiveModelTorusProof.md).

In `CentralizerModelStatement.{u, v, w}`, `u` is the universe of the local
field \(F\), `v` that of the underlying type of the twisted space and `w`
that of the topological group in which the order of \(\eta\) is read. The
three hypotheses, and the three results used to prove `IntegralFixedStatement`,
are used at universe `u`.
