# One normalization for regular slices and Whittaker coefficients

The comparison of regular coefficients in AGIKMS, Appendix D.4,
pp. 188–189, needs the orbital measures used for the character germ
to agree with those used to compute slices. The following is a derived,
conditional form of this compatibility.

## Rational and matrix coordinates

`RationalGermSlicesStatement` works over a nonarchimedean local field
\(F\) of characteristic zero with a complete norm. Let \(G\) be affine
and locally of finite type, and use the stable sets defined by conjugacy
over the specified extension \(K/F\). Suppose `MatrixIncidentData` holds
for a matrix subgroup \(H\), a Lie subspace \(Z\) over \(F\), a predicate
\(R\), a form \(\beta_0\), an invariant \(\chi\) and dimension \(d_0\).
The matrices can be over a finite extension of \(F\) with an
ultrametric norm.

Assume continuous group and linear equivalences \(b:G(F)\simeq H\)
and \(L:\mathfrak g(F)\simeq Z\) intertwine the actions, with conjugation
on matrices, and \(L\) takes brackets to commutators. The rational
pairing \(B\) is the pullback of \(\beta=t_0\beta_0\) with
\(t_0\in F^\times\), and \(\beta(y,z)=t(\operatorname{tr}(yz))\)
for an \(F\)-linear functional \(t\). A rational chart \(u\) satisfies
\(bu=eL\) on underlying maps, where \(e\) is a matrix exponential chart
at zero. For any regular \(x\), assume that every finite transversal
of its stable class by regular representatives is nonempty, has
separable matrix annihilators, lies in the fiber of \(\chi(Lx)\) and
covers that fiber by \(H\)-orbits.

## The common germ

The conclusion `RationalGermSlices` concerns a character family on
\(G(F)\) with a two-sided Haar measure \(dg\), a unitary additive
character \(\psi\), and a character germ \(D\) at one in the chart
\(u\) with \(u(0)=1\). Use the Fourier transform with pairing \(B\)
and additive Haar measure \(dy\). Assume the indicated square
homogeneities for the regular and lower terms, `GermModel.OrbitFiber`
for the specified finite-coordinate function and representatives
\(Y_r\), \(R(LY_r)\) for all \(r\), and \(D.\mathrm{dim}=d_0\).
Use the stated Hausdorff, local compactness and total disconnectedness
conditions on the groups, second countability on \(H\), continuous
action on \(Z\) and Borel measures.

There are positive scalars \(c,l,a_r\). The group measure becomes
\(c\,dg\) and the additive measure \(\nu=l\,dy\) is self-dual for
\(\psi B\). Its image under \(L\) is self-dual for \(\psi\beta\).
Multiply the regular distributions by \(a_r\), their coefficients
by \(c/(l a_r)\) and the lower coefficients by \(c/l\), leaving the
lower distributions fixed. The resulting germ \(D'\) still gives the
character expansion and has the orbit fiber property. There is a
commutator map \(d(y)z=yz-zy\) on \(Z\) with the following conclusions.

* `StableRowSlices` holds for \(D'\). For every kernel \(P\) with
  pairing \(B\) and group measure \(c\,dg\), take any orbital row of
  regular representatives \(X_j\) for the rational orbits of a regular
  stable class. Their Lie discriminants are nonzero. There are
  nonnegative real masses \(m_j\) common to all \(s\in F^\times\)
  of norm less than one. For each such \(s\), there is an index
  \(J(r)\) characterized by
  \[
   Y_r\in\overline{\{s^{2n}g^{-1}\cdot X_j:n\in\mathbb N,\ g\in G(F)\}}
   \quad\Longleftrightarrow\quad j=J(r).
  \]
  `KernelRows.MassSlices` gives nonzero frame masses for the Cartan
  measures of \(P\) and regular slices with coefficients \(w_{J(r)}\)
  for every row reweighted by
  \(|D_G(X_j)|_F^{1/2}m_j w_j\).
* Suppose \(LY_r\) is nilpotent and \(d(LY_r)\) has rank \(d_0\).
  For corresponding Whittaker subgroups and characters under \(b\),
  a matrix `PolarFiltration` with these measures gives
  `WhittakerLattices` on the rational side. If for every member of the
  family every Whittaker functional is a multiple of any nonzero one,
  its \(r\)-coefficient in \(D'\) is the indicator of a nonzero
  Whittaker functional.

The existence of a starting character expansion, a kernel with the
specified measures, and a polar filtration are separate inputs to
these applications.
