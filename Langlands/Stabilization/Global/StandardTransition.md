# Inverting standard-module multiplicities in a finite class

Arthur, *The endoscopic classification of representations*, §3.5,
p. 155, uses integral coefficients $n(\pi,\rho)$ expressing irreducible
characters in terms of standard characters. The leading standard
module occurs with coefficient one. The exponent decreases on every
other nonzero term. The order by exponent norm and finite classes
used for the comparison appear on pp. 159–160.

`LocalFamily.Expansion.Composition` takes the forward character formula
as input. The indices $a$ name standard characters and corresponding
irreducible quotient characters. Each standard character has its
quotient with multiplicity one plus a finite list of other constituents
with positive integral multiplicities $m(a,b)$. Every such $b$ has
strictly smaller exponent norm, the same ambient coordinate and the
same class label. The class map has finite fibres. Each local index
of the expansion is identified in character and ambient coordinate with
the head of a specified standard module. These are hypotheses on the
individual representations before comparison.

For an arbitrary complex function on the quotient labels let
\[
 (Mf)(a)=f(a)+\sum_{b\in\mathrm{rest}(a)}m(a,b)f(b).
\]
`StandardTransitionStatement` asserts the existence of finite integral
rows $n(a,-)$ such that
\[
 f(a)=\sum_b n(a,b)(Mf)(b)
\]
for every $f$. The diagonal entries are one. The class, ambient
coordinate and strict norm conditions persist in the inverse rows.
`Composition.standards` applies this conclusion to the quotient traces
to construct the `Standards` input of the elliptic Levi row formula.
