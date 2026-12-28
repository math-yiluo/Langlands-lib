# Transition for finite cups of place ratios

`RatioTransitionStatement` isolates the cup calculation in the transition
of the finite rigid classes of Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.3. It allows
arbitrary normalized ratio cocycles subject to a comparison equation.

Fix a number field and lifts of its places. For admissible \(i\le j\)
write \(p:Q_j\to Q_i\) for the quotient map and \(P\) for `Index.pushRatios`.
Given ratio cocycles \(a,A\) at \(i,j\), respectively, suppose there is
a function \(t:Q_j\to\operatorname{PlaceRatios}_i\) such that
\[
 a(\pi_i\sigma,p r)\,t((\pi_j\sigma)r)
 =t(\pi_j\sigma)\,(\sigma\cdot t(r))\,P(A(\pi_j\sigma,r))
\]
for every absolute Galois element \(\sigma\) and every \(r\in Q_j\).
Here \(\pi_i,\pi_j\) are the quotient maps from the absolute Galois group.
The use of \(\sigma\) specifies the action on coefficients in the
algebraic closure.

The assertion is that `LevelH2.down` sends the finite class formed from
\(A\) to the finite class formed from \(a\). The equation expresses
the comparison by the weighted divisor map of §3.1 in multiplicative
cochain form. This formulation separates the effect of changing the
field, set of places and exponent on the cup from the arithmetic question
of obtaining such a \(t\) for fundamental Tate cocycles.
