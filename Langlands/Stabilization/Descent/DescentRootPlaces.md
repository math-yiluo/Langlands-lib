# Orbit characters and the root tests outside the chosen places

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.7 (3), p. 765, deduces the two root tests (nr1) and
(nr2) of VII.1.6, pp. 760–761, for an endoscopic parameter from the
corresponding tests for its image. This is used for the sets of places
of VII.1.9, p. 767, in the comparison of VII.3.3, p. 790.

`DescentRootPlaces.Chart` refers to the two groups at the specified
completion. It supplies a pinned `StableCorrespondence.Data` and
identifies the coordinate tori with points of the pinned tori over the
algebraic closure. The direction of the torus quotient
\(\xi:T\to T'\) is opposite to that of the change of stable parameters.
The `lift` condition matches presentations in the twisted centres when
\(\xi(s)=t'\).

The root labels identify the ambient norm with the value of the sum of
the **distinct** roots in the pinned orbit, and the endoscopic norm
with an ordinary root value. We assume all endoscopic roots have type
one. On the character lattices we require
\[
  \xi^*\alpha'=N\alpha
  \quad\text{or}\quad
  \xi^*\alpha'=N\alpha+N\alpha
  \quad\text{with \(\alpha\) of type two or three in the second case}.
\]
These conditions, including the type restriction on doubling, are
geometric inputs. The charts have to exist at all places outside \(V\)
for the same changes of parameters as in `OutsideChanges`.

`DescentRootPlacesStatement` gives `RootComparison` for the global
parameters. Thus each local endoscopic value \(z\) is an ambient value
\(w\) or its square, and the latter case has the additional sign test
at \(w\). With `ParameterPlacesStatement` it follows that goodness of
the image implies goodness of the endoscopic parameter. The level and
inertia tests are separate from this conclusion.
