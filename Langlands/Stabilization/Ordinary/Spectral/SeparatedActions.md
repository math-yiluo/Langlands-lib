# Separating places in compact-finite coefficients

This gives a sufficient group-theoretic condition for the ordinary
character expansion on fibres used in the comparison of Arthur, *A stable
trace formula I*, §3, pp. 38–39 and §6, pp. 88–89.

Let \(p(x,y)\) be group-valued, with a base point \(x\) and coordinates
\(y_v\). In `SeparatedActions`, for each \(v\) one writes
\(p(x,y[v:=z])=a(x,z)b(x,y)\), with \(a\) continuous in \(z\).
For a compact subgroup \(K\), the additional requirement is
\[
  a(x,z) k b(x,y)=r_v(k) p(x,y[v:=z]) s_v(k), \qquad k\in K,
\]
for two maps from \(K\) to itself. These maps describe the complementary
and single-place parts of the compact action.

Take a strongly continuous unitary action \(\rho\) on a complex Hilbert
space whose restriction to \(K\) is admissible. For a \(K\)-finite vector
\(u\), let \(U\) be its compact orbit span. Unitarity turns the coefficient
with \(k\) inserted into
\[
 \langle \rho(r_v(k)^{-1})u,\; T\rho(s_v(k))u\rangle,
 \qquad T=P_U\rho(p(x,y[v:=z]))|_U.
\]
The orthogonal projection is valid because the first vector lies in
\(U\). As functions of \(k\), all these coefficients lie in the image
of the finite-dimensional space of endomorphisms of \(U\) under `matrix`.

`CompactInsertion.insert` therefore replaces \(\rho(b)u\) by one vector
in a fixed finite-dimensional space for all the functionals
\(w\mapsto\langle u,\rho(a(x,z))w\rangle\) at once. `slices` uses this
space for place \(v\). For finite sets of places and vectors, `expansion`
adds the descriptions and uses `FibreSlices.expansion` to get a uniform
finite sum of products of continuous local functions. Existence of the
group factorizations and compact finiteness of the input vectors are
hypotheses of this result.
