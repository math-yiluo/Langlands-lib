# The dynamic unipotent radical meets a full fixer in a compact open set

The module `Langlands.Endoscopy.Weighted.FacetFixerRadicalMass` (namespace
`Langlands.Endoscopy.Weighted.Facet`) treats a chart `C` realizing a transport
`t` at a position `v`. The hypotheses are
`WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`,
`C.NormalizedBy W` and `t.Position v`. Let \(\nu\) be a cocharacter of `C.G`
with affine dynamic unipotent scheme, and let \(u : U \to G\) represent the
dynamic unipotent subgroup \(U_G(\nu)\). The module shows that

\[
U(F)_v \;=\; \{\, b \in U(F) \mid u(b) \text{ fixes } v \,\}
\]

is a compact open neighbourhood of the identity in the point topology
`rationalPointTopology F U.X`. Consequently every Haar measure on \(U(F)\)
gives this set a finite positive mass. In Bruhat–Tits terms, \(U(F)_v\) is the
group \(U(F) \cap K_v\), where \(K_v\) is the full fixer of the position.
Normalizing a Haar measure on \(U(F)\) by the mass of \(U(F) \cap K_v\) is
possible because that mass is finite and positive.

Here "\(g\) fixes \(v\)" is the predicate `C.Fixes v g`. It says that \(g\)
has valuation height zero and that its geometric adjoint action preserves
every split bound `C.splitBound v d` (module `FacetBase`). These points
form the subgroup `C.fixer v` (module `FacetModelPieces`).

## Statements

- `isClosedEmbedding_unipotent_map C ν u hu` shows that the group homomorphism
  `rationalPoints.map u : U(F) → G(F)` is a closed embedding for the two point
  topologies.
- `isOpen_isCompact_fixer_unipotent hN hrank hv C hC hW ν u hu` shows that the set
  `{b | C.Fixes v (rationalPoints.map u b)}` is open and compact in \(U(F)\).
- `measureReal_fixer_unipotent_pos hN hrank hv C hC hW ν u hu du` proves
  `0 < du.real {b | C.Fixes v (rationalPoints.map u b)}` for every
  Haar measure `du` on \(U(F)\) with the Borel σ-algebra of the point topology.

The last statement is, word for word, the positivity clause of
`Facet.FixerRadicalStatement` (module `FacetFixerRadical`). That statement is
the radical change of variables normalized at the full fixer of a position.

## Proof

*Closed embedding.* The representative \(u\) of the dynamic unipotent
subgroup is a closed subgroup
(`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent`). That is,
its underlying morphism of schemes is a closed immersion. A closed immersion
of affine schemes induces a closed embedding on rational points for the point
topologies over the Hausdorff field \(F\)
(`isClosedEmbedding_rationalPointMap`, module
`AlgebraicGeometry.PointTopology.RepresentedSubgroup`). The map
`rationalPoints.map u` is by definition the composition \(b \mapsto b \gg u\)
on rational points.

*Open and compact.* The full fixer `C.fixer v` is open and compact in
\(G(F)\) by `fullFixerTopology` (module `FacetFixerOpenCompact`). Its topology
is `rationalPointTopology F C.G.X`, introduced as the local instance
`fixerTopology`. The preimage of an open set under the continuous map
`rationalPoints.map u` is open. The preimage of a compact set under a closed
embedding is compact (`IsClosedEmbedding.isCompact_preimage`).

*Finite positive mass.* The identity lies in the set, since
`rationalPoints.map u` is a monoid homomorphism and `C.fixer v` is a subgroup.
A Haar measure is positive on nonempty open sets (`IsOpen.measure_pos`) and
finite on compact sets (`IsCompact.measure_lt_top`). So the mass is a
positive real number (`ENNReal.toReal_pos_iff`).
