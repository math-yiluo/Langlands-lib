# Weighted pullback of the discrete trace

In *The Endoscopic Classification of Representations*, §3.2, p. 134,
Arthur invokes [A5, Lemma 4.3] for independence of the auxiliary data.
The reference is *The invariant trace formula II. Global theory*,
Lemma 4.3, p. 518. It asserts invariance of the discrete coefficient
under twisting by a one-dimensional character trivial on the rational
points. `HeckeTwistStatement` is a conditional transport statement for
the connected components, allowing a change of group and a character
simultaneously.

For a morphism \(p:H'\to H\) over the number field and a unitary
automorphic character \(\chi\) of \(H'\), the operation on tests is
\[
       f\longmapsto \bigl(y\longmapsto\chi(y)f(p(y))\bigr).
\]
`maps` requires membership in the target Hecke space. For a pure twist
the multiplier on representations corresponding to this convention on
tests is \(\chi^{-1}\).

`Spectral` specifies the trace formula inputs for this operation at a
fixed radius in compatible coordinates. The finite families of trace
terms are identified with equal weights. The classes at that radius
with the prescribed central character are paired before any restriction
to nonzero discrete coefficients. For each term, occurrence agrees and
the multiplicity operators on paired occurrences are unitarily conjugate.
For each test there are estimated lifts of the two central projections
with unitarily conjugate integrated actions on the classes contributing
on the first side. `Conjugate` includes the trace class condition on the
first operator. The statement takes these operator comparisons as
hypotheses. It does not construct intertwiners or identify the radius
coordinates for an arbitrary automorphic character.

Under the two component trace statements these conditions imply equality
of the discrete coefficients, a bijection on their nonzero supports
and equality of the invariant distributions after weighted pullback.
The last conclusion concerns the trace before subtracting any proper
endoscopic terms.
