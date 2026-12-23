# Integral families in the mixed diagram

This construction for AGIKMS, Theorem 6.5.1, Steps 1 and 2, builds the six
arrows of `Mixed.UpperSeries` from standard integrals, allowing each arrow
its own region of convergence. It also relates the rational presentations
on the common Levi to the matrix denominators of `PacketProducts`.

## One arrow

`Series.IntegralData` uses a Weyl change of parabolic, entire source twists,
a family of standard integrals on an initial set of characters reached on a
neighborhood of one mixed parameter, and a scalar on this set. It requires
rational continuation data for the scalar multiples of the compact integral
operators. `ofRatio` produces such data from a continued unnormalized family
and a regular-function fraction defined on the initial set.

`initial` uses the scaled same-Levi intertwiners to establish the local
intertwining law. The construction in `UpperContinuation` and the left
translation in `WeylChange` give `arrow` and its rational presentation.
The denominator is unchanged by this translation. `integral` identifies
the arrow on the initial set with the prescribed multiple of the Weyl
integral followed by the inducing identification.

For cancellation, suppose the original denominator and numerator are $b,M$.
`replaceDenominator` takes a regular $d$ and a polynomial operator family $N$
with $bN=dM$. It requires $d$ nonzero at some point of the mixed family.
Analyticity and the identity principle give a neighborhood in the initial
region on which $d$ stays nonzero. On the original initial set one can cancel
$b$ in the cross identity. Thus $N$ clears the same operators by $d$ on the
intersection with $d\ne 0$. `replace_agrees` uses the same cross identity to
prove equality on sections wherever both denominators are nonzero. It says
nothing about agreement of the zero conventions on the removed divisor.

## The two paths

`Mixed.IntegralDiagram` specifies the series and six integral families.
The top lift is the lift used to translate the first series, and the top
inducing identification is the identity on vectors. `sorted_eval` records
the resulting top formula on the initial set. Admissibility of the first
inducing representation propagates by twisting, transport through the Levi
isomorphisms and the inducing equivalences. Iwasawa decomposition gives
compact parabolic quotients, so normalized induction gives the four
admissibility fields of `upper`.

`matrix` assumes that the five regular denominators are nonzero at the mark.
It uses each whole denominator as the analytic factor nonvanishing there,
with an empty list of roots. For the bottom arrow it takes the specified
root decomposition in the labeled basis. This gives `MatrixFactors` without
any claim of regularity at the mark for the bottom operator. The existence
of the integral families, their normalization, the denominator hypotheses
and compatibility with a common Weyl system require separate arguments.
