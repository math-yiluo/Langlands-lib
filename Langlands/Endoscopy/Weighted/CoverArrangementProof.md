# Euclidean realization of the simply connected Levi cover (proof)

The module `Langlands.Endoscopy.Weighted.CoverArrangementProof` proves

`Langlands.Endoscopy.Weighted.coverArrangement : CoverArrangementStatement.{u, v, w, w'}`,

the proposition of [SimplyConnectedLevi](SimplyConnectedLevi.md), for all
universes and without further hypotheses: for every nonarchimedean local field
`F` and all data up to `CL : CoverLevi FLv`, there is a Euclidean realization
`CoverArrangement CL` of the cover (Waldspurger, *À propos du lemme fondamental
pondéré tordu* (2009), §4.4, p. 146). The statement module is used unchanged.

## Proof

The theorem is `coverArrangement_of_coverLeviTorus coverLeviTorus`:

- `coverArrangement_of_coverLeviTorus : CoverLeviTorusStatement → CoverArrangementStatement`
  (module [CoverArrangementReduction](CoverArrangementReduction.md)) builds the
  Euclidean space, the root realization and the torus of `CoverArrangement`
  from a split torus `S` with maps `fM : S → R_sc` and `τ : S → V.torus` having
  the properties of `CoverLeviTorusStatement`;
- `coverLeviTorus : CoverLeviTorusStatement` (module
  [CoverLeviTorusProof](CoverLeviTorusProof.md)) supplies such a torus: the split
  component of `R_sc`, composed with a multiplication map.

The Markdown pages of the two modules describe their proofs.
