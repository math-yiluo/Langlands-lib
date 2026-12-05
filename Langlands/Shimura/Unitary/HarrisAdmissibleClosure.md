# Closure of a compact-finite subrepresentation of the Harris group

`Langlands.Shimura.HarrisAdmissibleClosureStatement` concerns a strongly
continuous admissible unitary representation \(\pi\) of the real Harris
norm-one group \(G\). Write \(K\) for its Harris compact subgroup. Suppose
that a \(K\)-subrepresentation \(W\) consists of \(K\)-finite vectors.
Assume also that along every curve with a Harris tangent at the identity,
the orbit of each \(w\in W\) has derivative at zero belonging to \(W\).
Then \(\overline W\) is \(G\)-invariant and its \(K\)-finite vectors belong
to \(W\).

`Langlands.Shimura.harrisAdmissibleClosure` derives the recovery of
\(K\)-finite vectors in \(\overline W\) from
`Langlands.Archimedean.admissibleCompactFiniteClosure`. An intertwiner into
\(W\) gives an intertwiner into the ambient representation by composition
with inclusion, so the ambient admissibility gives the finite-dimensional
intertwiner spaces required for \(W\) in that theorem.

Let \(P\) be the orthogonal projection onto \(\overline W\). Continuity
gives \(K\)-invariance of \(\overline W\), so unitarity makes \(P\)
commute with \(K\). For a smooth \(K\)-finite vector \(v\), recovery gives
\(Pv\in W\). Fix an exponential curve \(c\) and denote differentiation
of its orbit at zero by \(A\). The derivative assumption gives
\(A(Pv)\in W\), and unitarity gives skewness of \(A\) on the vectors
involved by differentiating the invariant inner product. Applying
skewness to \(v,Pv\) in both orders and to \(Pv,Pv\), and using
\(P A(Pv)=A(Pv)\), yields
\[
  \langle Pv,Av\rangle+\langle PAv,v\rangle=0 .
\]
The two terms are continuous in the smooth-vector topology given by word
derivatives. The density theorem in `CompactSmoothFiniteDensity` extends
this equality to every smooth \(v\). Translates \(\pi(c(t))v\) are smooth,
so the equality gives zero derivative at every \(t\) for the function
\(t\mapsto \langle P\pi(c(t))v,\pi(c(t))v\rangle\). Constancy of this
function extends to every Hilbert vector by norm density from
`Langlands.Archimedean.lieGroupSmoothDensity`.

For \(v\in\overline W\), that constancy and unitarity give
\(\langle P\pi(c(t))v,\pi(c(t))v\rangle=\|\pi(c(t))v\|^2\).
By orthogonality the translate lies in \(\overline W\). The generation
theorem `harrisUnitaryGroup_eq_top_of_compact_exp` then proves
\(G\)-invariance in positive rank. In rank zero the matrix group is
trivial.
