# The source constant term on orbital classes

This is the passage from the normalized test integral to the map of
orbital quotients in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.4 p. 34 and I.3.1 pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
For the normalized test integral see [ParabolicIntegral](ParabolicIntegral.md)
and Waldspurger, *La formule des traces locale tordue*, §5.4 p. 125
(`waldspurger-2012-formule-traces-locale-tordue`, PDF SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).

## Inputs

Work over a nonarchimedean local field of characteristic zero with
[LeviCoordinates](LeviCoordinates.md) and [Source](Source.md) data for
both groups. `SourceRestriction` requires the Iwasawa formula for the
chosen measures, restriction of the character to the Levi, triviality
on the radical and identification of measured neutral centralizers by
the inclusion at points regular on both sides. The source and Levi
orbital families must converge.

`LeviSeparationStatement` asks that vanishing of the Levi orbital forms
on this common regular set imply vanishing on the entire Levi regular
locus. This is the separation needed to characterize a Levi orbital
class by the regular equality on p. 56. A possible route is density of
the common locus and local constancy of orbital integrals with locally
compatible choices of measures. Rescaling the neutral Haar measure at
one point leaves the vanishing test at that point unchanged.

## Conditional descent

`SourceRestriction.evaluation` applies the two radical determinant
statements and `ParabolicOrbitStatement`. It replaces the square root of
the Lie modulus by the nonnegative analytic root, transports the common
centralizer measure and uses convergence at the ambient point. For a
Schwartz–Bruhat test $g$ given by the normalized constant term of $f$,
it obtains

$$
 I^{\widetilde M}(p,\omega|_M,g)=I^{\widetilde G}(j(p),\omega,f).
$$

`eq_of_eval` applies separation to the difference of representatives.
`descent` takes the linear map given by `ParabolicTestStatement` and
composes it with passage to Levi orbital classes. For a source test in
the common kernel, evaluation and separation show the result is zero.
The quotient lift therefore exists. Evaluating it on representatives
gives the stated regular identity on classes. The proof uses `eq_of_eval`
to deduce uniqueness from this identity alone. In particular, for a fixed
inclusion and fixed orbital families, the map is determined independently
of which test integral supplies those evaluations. The geometric and
analytic inputs to this argument remain hypotheses.
