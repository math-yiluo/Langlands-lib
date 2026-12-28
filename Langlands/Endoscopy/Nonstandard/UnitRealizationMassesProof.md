# Positive masses of matched centralizers: finiteness and the discriminant comparison

This module proves `MatchedPositiveReductionStatement` of
[UnitRealizationMasses](UnitRealizationMasses.md), as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.matchedPositiveReduction`:
`MatchedMassStatement` implies `MatchedPositiveStatement` of
[UnitRealizationSteps](UnitRealizationSteps.md).

All declarations are in `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization`.

## Absolute values of `p`-units

Let $F$ be a nonarchimedean local field with residue characteristic $p$, and
write $|\cdot|$ for `LocalField.residueNormalizedAbsoluteValue F`.

- `natCast_abs_eq_one`: if $p \nmid n$ then $|n| = 1$. The image of $n$ in the
  residue field is nonzero, because the residue field has characteristic $p$,
  so $n$ is a unit of the valuation ring and has valuation one; then
  `Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq` compares it with
  $1$.
- `ratCast_abs_eq_one`: if the rational $q$ is a $p$-unit (`RatPrimeUnit`,
  neither the numerator nor the denominator divisible by $p$), then $|q| = 1$,
  by writing $q$ as the quotient of its numerator, up to sign, by its
  denominator.

## Finite positive masses

`positiveStabilizer_mass`: let $F$ be a nonarchimedean local field of
characteristic zero, `X` a regular toral point and `Y` a rational point of
`stableToralClass A.pin X`. For every `m : OrbitMeasures dg Y`, the stabilizer
measure `m.dt` gives `positiveStabilizer A Y` a mass in $(0, \infty)$.

The proof uses three results of the Library. By
`Weighted.regularToralStabilizer` ([RegularToralStabilizer](../Weighted/RegularToralStabilizer.md))
the scheme centralizer of `Y` is represented by a maximal torus
$j : T \to G$; in particular $T$ is a torus and $j$ a closed subgroup. By
`Weighted.RationalLie.stabilizerStatement` there is then an isomorphism $f$
of topological groups from $T(F)$ onto the stabilizer of `Y` in $G(F)$. A
continuous group isomorphism preserves the test $t^{p^m} \to 1$, so
`positiveStabilizer A Y` is the preimage under $f^{-1}$ of the subgroup
`torusPositive T` of [TorusPositive](../Weighted/TorusPositive.md). By
`Weighted.torusPositive_properties` that subgroup is open and pro-$p$, hence
compact. So `positiveStabilizer A Y` is open, compact and contains $1$, and
the Haar measure `m.dt` gives it positive and finite mass. This is the
argument of `Weighted.LieSumData.InducedByTorus.exists_positive_mass` in
[PositiveCosets](../Weighted/PositiveCosets.md), here for the stabilizers of
[TripleTransfer](TripleTransfer.md).

## The reduction

Take the bound $N$ of `MatchedMassStatement` for the given rank bound. For
the triple `T`, measure families `D` and `E` and indices `i` and `k`, the
mass statement gives the equality of the positive masses, and
`positiveStabilizer_mass`, applied to `D.point i`, which lies in the stable
class of `X` by `D.reps.mem`, gives $0 < dt_i(T_i^{+}) < \infty$. The proved
`LieKernel.discriminantRatio` ([DiscriminantRatioProof](../LieKernel/DiscriminantRatioProof.md)),
applied to `T.toLeviTriple`, to `D.point i` and to `E.point k`, which lie in the
stable classes of `X` and of `T.toLeviTriple.lieMap X` by `D.reps.mem` and
`E.reps.mem`, gives that the discriminant factor of `D.point i` is positive and
that the factor of `E.point k` is $r$ times it, where $r$ is the square root of
$|\prod_i b_i|$. Every scale $b_i$ is a $p$-unit, so $|\prod_i b_i| = 1$ by
multiplicativity and `ratCast_abs_eq_one`, and $r = 1$.
