# Whittaker lattices in split classical groups

`Langlands.Endoscopy.SplitBC.SplitFiltrationStatement` concerns the split
symplectic group and split odd special orthogonal group of rank \(n\) over
a nonarchimedean local field \(F\) of characteristic zero. Write \(Y\) for
the Lie algebra with its module topology, and use the trace pairing
\(\beta(A,B)=\operatorname{tr}(AB)\). Use the pinned upper unipotent
and the Whittaker character defined by the given additive character \(\psi\).

The statement gives symmetry and nondegeneracy of \(\beta\), a matrix
exponential chart \(e\) around zero, an element \(X\) in the torus orbit
of the sum of the negative simple root vectors, and \(d=[X,-]\). It also
exhibits all the nonzero coefficients of \(X\) in these root directions.
There is a compact open additive subgroup \(L\) of \(Y\) with annihilator
\(B\) for \(\psi\circ\beta\) such that for every \(s\in F^\times\)
\[
  d^{-1}(s B)=sL+\ker d .
\]

The construction supplies scales \(t_k\in F^\times\) tending to zero.
Assume the group is locally compact and totally disconnected, with
Borel Haar measure \(\mu\), and give \(Y\) additive Haar measure \(dY\).
Suppose that on every compact open set in a fixed small neighborhood
of zero the measure \(dY\) agrees with \(\mu\) on its exponential image
and on every conjugate of that image. If a distribution \(D\) and
dimension \(m\) satisfy `OrbitPatch` for the radii of \(t_k\) and sets
\(X+t_k B\), then `WhittakerLattices` holds with those measures,
distribution, character and center.

This is a derived step for the regular coefficient comparison in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, Appendix D.4, pp. 188–189. The conjugated subgroups and
character comparison follow the method of S. Varma, *On a result of
Moeglin and Waldspurger in residual characteristic 2*, Lemmas 5–6,
Remark 3 and the proof of Lemma 9(a), PDF pp. 8–10, 12 and 20.
