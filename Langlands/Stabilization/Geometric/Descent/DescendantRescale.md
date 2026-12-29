# Rescaling the unipotent basis on a descendant

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–16, uses component orbits of unipotent distributions on the
connected centralizer to specify the ordinary Jordan basis. The regular
orbital normalizations come from *A stable trace formula I. General
expansions*, §1, (1.4) and (1.6). This module describes a change of
coordinates on the descendant that respects those normalizations.

Fix a tuple \(k\) of local components of the descendant. A regular
orbital label among the unipotent coordinates at \(k\) must represent
the identity class modulo the central torus. Indeed every lift of its
orbit is semisimple, so uniqueness of the Jordan part identifies the
orbit with its semisimple class, which is the identity class at \(k\).
Injectivity of the orbital indexing gives `RegularUnip.unique`.
There may be no such regular label.

Let \(R\) be ordinary germ transport on a Jordan slice, and multiply
the descendant invariant basis vectors by units \(s_i\) with \(s_i=1\)
on every member of every regular stable class. `rescaleDescendant`
keeps the two systems of regular orbital measures and all matching
relations on tests. The descendant regular germ is unchanged pointwise
on the samples. The component mean is independent of the basis, and
each rescaled unipotent coordinate still kills the kernel of the germ.
Evaluating both transports on the same matched test proves
\[
      R_{\rm new}(i) = s_i R(i)
\]
for every unipotent index at \(k\), including the nonorbital indices.
