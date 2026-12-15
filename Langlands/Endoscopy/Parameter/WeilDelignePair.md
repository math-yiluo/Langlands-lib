# From a local GL parameter to a Weil–Deligne pair

For a nonarchimedean L-parameter $\varphi$ as in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §§1.1 and 1.5, choose a positive continuous real norm
$\nu$ on the Weil group. Define

$$
r(w)=\varphi\big(w,\mathrm{diag}(\nu(w)^{1/2},\nu(w)^{-1/2})\big).
$$

This specialization uses the Deligne factor of the L-parameter. It can
be applied after `associatedHom` has specialized the Arthur factor of an
A-parameter and the L-parameter conditions have been verified.

`wdPair` combines $r$ with the upper root derivative $N$ of
`DeligneMonodromy`. It takes an algebra equivalence from matrices to the
endomorphisms of the desired space and a complex unit character $\chi$
whose values equal $\nu$. `wdCoordinates` gives the standard choice with
a universe lift. By the scaling formula, $r(w)Nr(w)^{-1}=\chi(w)N$.
The positive square root makes both diagonal entries continuous.
Entrywise polynomial evaluation and continuity on the Weil factor then
give continuity of $r$. The algebra equivalence acts continuously into the
module topology by linearity.

`wdPairEquiv` uses the same change of basis for $r$ and $N$, differentiating
the intertwining identity for $N$. This yields `wdClass` on conjugacy
classes for fixed coordinates. These constructions keep the norm convention
explicit and do not assert a classification of Weil–Deligne pairs.
