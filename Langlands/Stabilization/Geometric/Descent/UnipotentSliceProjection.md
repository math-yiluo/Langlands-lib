# Ordinary projection at the induced levels of a descendant

Arthur, *A stable trace formula I. General expansions*, §2, pp. 27–30,
(2.4)–(2.6), gives the support factorization and the ordinary coefficient
sum used in *A stable trace formula II. Global descent formulas*, §1,
pp. 12–13, (1.4). This module derives a choice of levels for that sum
on a unipotent descendant. It assumes `UnipotentRawProjectionStatement`
for the reduction of the projection condition on unipotent classes.

For a global component, `integral_of_adelicLevels` converts eventual
membership for each adelic point to eventual containment of the integral
subgroups. At each place where containment fails choose an integral
point outside the level and use the identity at every other place.
`restricted_integralLevels` realizes the tuple adelically. Its eventual
membership forces the desired containment off a finite set.

`RawSource.changeLevels` keeps the same exceptional set, raw values and
coefficient family. Under finiteness of rational unipotent labels at
single places, apply the assumed characterization of projection at
both systems of levels. Its right side is independent of the levels.
`RawSource.throughQuotient` uses the change of quotient presentation
on the component in question. Given elliptic inputs and measured pure
representatives, `RawSource.coefficient` also computes the ordinary
coefficient at each such label as the raw value times the orbital ratio.
It uses the extension of the projection condition to all unipotent labels.

`SystemSlice.levels` replaces only the distinguished component of the
levels from the raw families, using the levels induced by the bounded
representative and its conjugator. If these induced levels are
hyperspecial outside the exceptional set and the ambient levels on the
chosen component are adelic, `SystemSlice.projection` gives the quotient
projection for the resulting family. The other components retain their
original levels and inherit both properties from the raw source.
