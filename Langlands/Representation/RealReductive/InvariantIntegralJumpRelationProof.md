# The jump of Harish-Chandra’s invariant integral

`Langlands.RealReductive.invariantIntegralJumpRelation` proves
`InvariantIntegralJumpRelationStatement` for Schwartz functions. The jump is
the limit from positive parameters minus the limit from negative parameters.
The [statement](InvariantIntegralJumpRelationStatement.md) explains how the
ρ-cover normalization relates to Bouaziz, *Intégrales orbitales sur les groupes
de Lie réductifs* (1994), §3.2, condition I3, printed pp. 579–580. See also
Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.3,
(11.34)–(11.36), printed p. 398, and §XI.4, printed pp. 402–403.

## Proof

The proof applies `invariantIntegralJumpRelationReduction` to
[`invariantIntegralRegularity`](InvariantIntegralRegularityProof.md) for the existence of
the limits and [`invariantIntegralJumpIdentity`](InvariantIntegralJumpIdentityProof.md)
for their difference.

For a noncompact imaginary root \(\alpha\), `invariantIntegralJumpRelationReduction`
constructs a normalized root plane. For every such plane \((T,U,V)\) it takes
\(\mathfrak h'=\ker\alpha\oplus\mathbb R V\), of split rank one higher, and
\(\kappa(Y)=Y-\operatorname{Im}\alpha(Y)T\). At a point on this wall alone,
the underlying element belongs to the new Cartan subgroup and each lift there
is imaginary-regular. On the original Cartan, the weight-zero bound for the
word \(T::u\) bounds the derivative of the word \(u\) along the transverse curve
on each regular side. This gives both one-sided limits.

For the difference formula, the proof of `invariantIntegralJumpIdentity`
applies `invariantIntegralJumpIdentityReduction`. This reduction first
uses `semiregularOrbitalDescent` to express the two Cartan germs for compactly
supported tests using a common rank-one family. Descent fixes the nonzero
constant \(c\) before the function and word are chosen. `rankOneOrbitalProfile`
gives the local calculation yielding \(c\) times the derivative of the given
smooth extension on the new Cartan, with each letter \(Y\) replaced by
\(\partial(\kappa(Y))+i\operatorname{Im}\alpha(Y)\partial(V)\).
Finally, `schwartzCompactApproximation` supplies compactly supported approximants.
Regularity bounds the error uniformly on both Cartans for each word, so the
identity passes to the two limits and the transformed derivative with the same
constant \(c\).
