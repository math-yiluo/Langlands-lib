# The ordinary term over an equisingular class

In Mœglin–Waldspurger, vol. 1, II.2.10, pp. 273–274, the support is
specified by a semisimple class in the twisted Levi. `EquisingularClass`
uses rational twisted conjugacy when `st = false` and geometric conjugacy
of rational points when `st = true` in the inner case. At each member
$p$ it requires an ambient semisimple model at $j(p)$ whose connected
centralizer inclusion factors through the Levi. The chart $j$ includes
the translation of the origin. `sourceOver M O` includes points with
commuting unipotent part over $O$.

`RowNeighborhood` retains the features of the neighborhoods of II.2.1–2,
pp. 260–261, needed for cutoff. The set is clopen, invariant by rational
conjugacy and contains the whole inverse image of $O$ under passage to
semisimple parts. The stable version is also saturated on regular stable
classes. MW impose invariance under passage to semisimple parts everywhere.
Here only containment above $O$ is required. `nearbySpan` takes linear
combinations of rows inside the cut that are strongly regular in both the
Levi and the ambient group.

`OrdinaryOnRows` records the finite rank, support and testwise expansion
of the ordinary Levi germ $g$ in II.2.1–2, restricted to those rows.
It uses a linear extension to the dual. For each Levi test $h$ it requires
$g(r_p)(h)=r_p(h)$ on a neighborhood that may depend on $h$. The row
$r_p$ is a normalized orbital integral or the sum over the rational
classes in its stable class, with coherent measures in the latter case.

`EquisingularExpansion` specifies the surviving term of the weighted
developments of II.2.3(1), p. 263, II.2.4(2) and II.2.5, pp. 264–265,
and II.2.6(8), p. 270. For each indicated integral $I$ and ambient test
$f$ the required identity near the class is

$$I(r_p,f)=I(g(r_p),f).$$

The same ordinary germ is used for both integrals in a comparison.
These are hypotheses about the expansions after the higher terms vanish.
The coordinates use the chosen Levi and ambient Haar measures, with
the square root discriminant included in each orbital form.
