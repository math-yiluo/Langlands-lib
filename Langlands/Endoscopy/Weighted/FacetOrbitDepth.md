# Toral orbits and support of grade tests

Waldspurger, *Endoscopie et changement de caractéristique*, Lemma 3.2(ii),
relates depth on a semisimple orbit to the valuations of the characters on a
toral representative. `OrbitDepthStatement` isolates the necessary inequality
at one position, in geometric split coordinates. If a geometric conjugate of a
toral vector lies in the split lattice of depth $d$, every character value
on the original toral vector must have valuation at least $d$.
The rank and prime hypotheses are those of `WaldspurgerGood`. The split
chart inherits its root vectors from a system of words, possibly in a larger
root system. The geometric formulation is a strengthening for use after
changing apartments. It allows arbitrary geometric toral coordinates and
conjugator and requires no rationality of the chosen toral representative.
The split calculation underlying the inequality is to scale the filtration
to depth zero and compare the integral element with its toral part after
triangularization.

`Chart.OnOrbit X y` uses a toral point $X$ over the tame field and a rational
Lie vector $y$. The element conjugating the former to the extension of the
latter lies over the separable closure. Thus the torus used for the orbit
need not be the torus of the rational chart for the test. Assuming
`OrbitDepthStatement`, `Chart.OnOrbit.bound` rewrites lattice membership by
`Chart.Coordinates.splitBound_iff` and changes the real valuation inequality
back to the rational one via `TameGrading.val_eq`. `Chart.OnOrbit.test_zero`
then evaluates the extension by zero of an arbitrary grade test when one
coordinate of $X$ has valuation strictly below $d$.

The complementary strict inequality is the setting of Lemma 3.3 of the
same paper. `Compact.NilpotentSupport` specifies the required property of
the realization in `FacetGrading`. When every character value has valuation
strictly greater than $d$, any rational orbit point in the lattice must
reduce to a nilpotent element in the ambient finite-field Lie algebra.
`Compact.NilpotentSupport.test_zero` proves, by separating membership in
the lattice from its complement, that this property suffices for the
vanishing of an inflated test that is zero on nilpotent elements. The
existence of compact reductions with this property is separate from these
implications.
