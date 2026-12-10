# Summing mixed derivatives on a finite central cover

`coverSchwartzSeries` gives the pointwise sum of a sequence in
`CoverSchwartzSpace R p μ`. The hypotheses are a summable global bound
for each mixed orbit derivative and summable norms in each weighted
\(L^1\) coordinate. The criterion uses the given homomorphism, measurable
space, and measure of the Schwartz space and applies in particular to
finite central covers.

Each compatible family of continuous orbit derivatives agrees with the
canonical words by induction, using uniqueness of the derivative at zero.
The sums of the canonical mixed derivatives are continuous by uniform
convergence. Along a left or right orbit their derivatives can be summed
by the summable bound for the next word. For each weight, the pointwise
derivative series represents the \(L^1\) sum almost everywhere, so it is
in \(L^1\). This also identifies each coordinate of `coverSchwartzSeries`
with that \(L^1\) sum. The initial topology of the coordinates gives
`hasSum_coverSchwartzSeries`.

The summation criterion uses the mixed-derivative description of
`CoverSchwartzSpace` and the termwise differentiation and \(L^1\)
summation theorems. It applies to sums of the type used by Bernstein
and Krötz in *Smooth Fréchet Globalizations of Harish-Chandra Modules*,
§12.1.5, Lemma 12.7.
