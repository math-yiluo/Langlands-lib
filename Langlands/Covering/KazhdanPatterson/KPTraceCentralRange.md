# Central action on the image of a cutoff test

`KPTraceCentralTest.central_range` shows that integrating the cut test against
the right regular action on a left quotient gives a vector on which every
central element acts by the specified character. The subgroup defining the
quotient is discrete and the orbit map of the input vector is continuous.
The result explains how central averaging in `KPTraceCentralTest` selects a
central character in the spectral expansion.

For a continuous coefficient $L$ on the group, `coefficient` is the function
$$z\longmapsto \omega(z)\int f(g)L(z^{-1}g)\,dg.$$
Fubini's theorem and left invariance identify its integral against the cutoff
with the pairing of the cut test against $L$. If $L$ is left invariant by the
central elements in the subgroup, this new coefficient is periodic under the
same subgroup since the character is trivial there.

`kpTraceCutoff.integral_periodic` gives independence from the cutoff. Apply
`kpTraceCutoff.sum_integral` to the product of the other cutoff and the
periodic function. Interchanging the cutoffs then amounts to inverting the
summation index and translating each integral. Consequently translating $L$
by a central element contributes just the character factor, since the
translated cutoff is again a cutoff.

For the application to $L^2$, central subgroup elements act trivially on the
quotient, as one sees on representatives. Apply the scalar translation
identity to every continuous linear functional evaluated on the orbit map.
Such functionals commute with the Bochner integral and separate points,
which gives the claimed vector identity.
