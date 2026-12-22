# A uniform jet bound for integral Lie conjugates

Let \(G\) be a smooth connected affine group over a nonarchimedean local
field \(F\), let \(B\) be a smooth integral model, and let the full
centralizer of \(x\in\operatorname{Lie}(G)(F)\) be a maximal torus.
Fix \(\pi\in F\) with \(|\pi|<1\), for example a uniformizer.

`LocalModel.uniform_lattice_pow` gives \(N\in\mathbb N\) such that for all
\(n\ge N\) and all valued extensions \(K/F\) with compatible integer ring
maps, `StableLatticeAt B x K (π ^ n)` holds. More explicitly, write \(M_K\)
for the Lie lattice of \(B_{\mathcal O_K}\) and \(x_K\) for the scalar
extension of \(x\). For every \(w\in M_K\) commuting with \(x_K\) and
every \(g\in G_K(K)\),
\[
  \operatorname{Ad}(g)x_K\in M_K
  \quad\Longleftrightarrow\quad
  \operatorname{Ad}(g)(x_K+\pi^n w)\in M_K .
\]
The fields in Lean lie in the same universe. The bound is independent
of the degree of the extension and applies in particular to the
unramified case.

Choose a basis of the lower Lie lattice by `UnipotentHaar.exists_basis_lattice`.
The coordinate comparison `uniform_integralCoordinates` supplies a
nonzero radius \(r\in F\) valid for all valued extensions. For any
\(|s|<|r|\), the coordinates of \(s w\) are strictly bounded by \(|r|\)
by `lattice_baseChange_iff`. The Lie bracket and conjugation agree with
their counterparts over \(K\) under the canonical base change equivalence.
Transporting both sides of the coordinate comparison back to the upper
lattice gives `uniform_lattice_radius`. Finally the local field norm
represents the valuation order, so \(|\pi^n|<|r|\) for all sufficiently
large \(n\).
