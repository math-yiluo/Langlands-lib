# Triangular projection for the regular trace pairing

Let \(F\) be a field of characteristic zero with a topology. Work in the
matrix Lie algebra of the split symplectic or split odd special orthogonal
group of rank \(n\). Write \(\beta(u,v)=\operatorname{tr}(uv)\). Let \(X\)
belong to this Lie algebra and be the sum of the negative simple root
vectors with nonzero coefficients in \(F\).

`SplitProjectionStatement` gives a continuous linear projection \(q\)
retaining the strictly upper entries and a linear map \(d(m)=[X,m]\).
The skew form
\[
 B(m,y)=\beta(d(m),y)=\operatorname{tr}(X[m,y])
\]
satisfies \(B(qm,y)=B(m,y-qy)\). The kernel of \(q\) contains the
centralizer of \(X\) and is orthogonal to \(X\) for \(\beta\).

These matrix identities supply the complementary projections used to
construct a lattice adapted to the orbit form. They are a step toward the
regular coefficient comparison of AGIKMS, Appendix D.4, in the setting
of the small subgroups of Varma, Lemmas 5–6.
