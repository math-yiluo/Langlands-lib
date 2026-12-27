# Hecke units for a family of enlargements

This applies the Hecke test convention and unit used for adjoining
places in J. Arthur, *A stable trace formula I. General expansions*,
§§1–2, pp. 13–14 and 30–34. The individual ordinary expansions are
modeled on *A measure on the unipotent variety*, Theorem 8.1, p. 1269
and the number field discussion on p. 1273.

On a finite set of nonarchimedean places `finiteHecke` consists of
locally constant functions with inverse central character and compact
support modulo the center. The compact sets for two functions can be
united for their sum, and scalar multiplication preserves the support
bound. `IntegralUnit.mem` uses the translation law, local constancy and
compactness proved in `UnipotentIntegralUnit`.

For each product space in `HeckeProducts` assume that its added-place
test space contains `finiteHecke`. This permits `unitTest` to select
the explicit function coming from the distinguished integral groups.
At every place outside the original set, the raw source gives
triviality of the local character on elements of the central torus
that lie in a compact subgroup. For arbitrary central elements $z$
the translation factor remains $\zeta_W(z)^{-1}$.
`heckeLevel` uses this function on the ambient group
and `leviTest` makes the same choice on each proper Levi.

`UnitExpansion` requires the ordinary expansions on common tests and
splitting on the orbital basis with these unit tests. At places where
the original levels agree with the integral ones, `UnitExpansion.added`
applies `addedOfBasis` with the spherical property just proved. The
other inputs include local class finiteness, Hecke realization and the
raw lift, factorization, restriction and conjugacy measure results.

`familyOfUnits` intersects the cofinite set for these ordinary inputs
with the simultaneous set of level agreement from the adelic product
condition. It selects the data on that intersection, retaining the
ambient normalization in `familyOfUnits_spherical`. The product bases,
ordinary expansions, weighted splitting and local weights are inputs.
The argument controls the exceptions coming from level agreement and
allows additional exceptions for the ordinary input. Compatibility
with endoscopic transfer at the new place is a separate condition.
