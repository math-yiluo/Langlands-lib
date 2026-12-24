# Projection at the levels of a descendant

In the rational descent formula of Arthur, *A stable trace formula II. Global
descent formulas*, §1, (1.4), the unipotent coefficients belong to the connected
centralizer. This module relates the choice of levels in that formula to the
projection of raw coefficients in *A stable trace formula I. General expansions*,
(2.4) and (2.6).

`RawInvariant.ThroughQuotient` asks for a central extension whose kernel is the
specified torus and, after identifying the two tori, for `RawInvariant.Projection`
at the admissible elliptic labels of the given unipotent block.
`UnipotentIndices.Ratios.rawAt` evaluates the raw function at a pure representative
with its chosen measure. Given a finite enumeration, hyperspecial levels outside
$S$, outside conjugators for the representatives and the elliptic inputs,
`projection_of_quotient` transports along the kernel equality. It uses
`UnipotentClassStatement` for ellipticity and applies `Ratios.projection` with
`UnipotentCentralProjectionStatement`.

`InvariantTerm.DescendantLevels` records an adelic lift of the level condition
for the quotient image, descendant levels hyperspecial outside $S$, and existence
of unipotent representatives at each finite set of places. At the distinguished
component the level is the pullback of the conjugated ambient level. No such
identification is imposed at the other components.

* `hyperspecial_at` transfers the hyperspecial hypothesis to this pullback.
* `meets` uses `UnipotentIndices.meets` and the adelic property of the pullback.
  It requires the boundedness and outside conjugacy statements for unipotents,
  all archimedean places in $S$, and an adelic ambient level.
* `pair_meets` rewrites the lift condition using `levelLifts_eq`, then combines
  its semisimple part with `meets` via `GlobalDescendant.pair_meets`. This also
  requires the rational component ratio statement, hyperspecial ambient levels
  outside $S$ in the given component, and boundedness of the semisimple lift.
* `projection` supplies the outside conjugators to `projection_of_quotient`.
  The raw projection and the existence of the required levels remain hypotheses.
