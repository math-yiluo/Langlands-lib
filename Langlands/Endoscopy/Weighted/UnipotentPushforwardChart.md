# The unipotent change of variables from weighted coordinates

The module `Langlands.Endoscopy.Weighted.UnipotentPushforwardChart` reduces
[`UnipotentPushforwardStatement`](UnipotentPushforward.md), the change of
variables \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) from \(U(F)\) to
\(\mathfrak u\) of J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §4.4, p. 146, to the existence of weighted
coordinates on \(U(F)\) and \(\mathfrak u\). These are the coordinates
described under "Mathematical justification" on the statement's page. The
\(\mathcal O\)-model of the unipotent radical of \(\chi\) is an affine space
whose coordinates \(y_1,\dots,y_n\) have positive \(\mathbb G_m\)-weights
\(d_1,\dots,d_n\). In these coordinates left translations and the map
\(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) are triangular for the filtration by
weight. This file takes the coordinates and their properties as hypotheses
and does not construct them. The measure theory is the abstract theorem
`UnipotentPushforward.lintegral_comp_eq_of_chart` of
[`UnipotentPushforwardMeasure`](UnipotentPushforwardMeasure.md).

Notation is that of the statement's page: \(F\), \(G\), the integral model
`M`, the cocharacter \(\chi\) with generic cocharacter \(\lambda\), \(U(F)\) =
`IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)`, \(\mathfrak u\) =
`unipotentLie M χ`, \(K\) = `M.integralPoints`, \(\mathfrak g_{\mathcal O}\) =
`RationalLie.lattice M`, \(Z\) = `leviLie M χ z`, and
\(t^{-1}\cdot Z\) = \(\mathrm{Ad}(t^{-1})Z\) (`RationalLie.rationalAdjoint`).
The topologies and \(\sigma\)-algebras on \(U(F)\) and \(\mathfrak u\) are the
ones of the statement (`unipotentPointTop`, `unipotentPointMeasurable`,
`lieSpaceTop`, `lieSpaceMeasurable`, made local instances here).

## The weight filtration

For weights \(d\colon \mathrm{Fin}\,n \to \mathbb N\), `coordFiltration F d i`
is the subspace of \(F^n\) of vectors whose coordinates of weight at most
\(i\) vanish:
\[
W_i = \{v \in F^n : v_j = 0 \text{ whenever } d_j \le i\}
\]
(`mem_coordFiltration`). If all \(d_j > 0\), then \(W_0 = F^n\), and
\(W_r = 0\) for \(r = \max_j d_j\).

## Statements

`lintegral_unipotentPushforward_of_coordinates` assumes
`hbij : UnipotentBijectionStatement`, the setting and the data of
`UnipotentPushforwardStatement` (normalized Haar measures \(du\) and \(dN\),
\(z\), `hu`, \(\det(\mathrm{ad}Z|\mathfrak u) \ne 0\), a measurable
\(\varphi\)), and `LocallyOfFiniteType G.X.hom`. It further assumes:

- weights \(d_j > 0\) (`hd`);
- a homeomorphism \(E\colon F^n \to U(F)\) whose left translations are
  unipotent triangular (`htrans`): if \(w_j = 0\) for \(d_j \le i\), then
  \(E^{-1}(gE(y+w))_k = E^{-1}(gE(y))_k + w_k\) for \(d_k \le i+1\);
- a continuous linear isomorphism \(\ell\colon F^n \to \mathfrak u\);
- `hNmem`: \(\mathrm{Ad}(t^{-1})Z - Z \in \mathfrak u\) for every
  \(t \in U(F)\), so that \(N(t) = \mathrm{Ad}(t^{-1})Z - Z\) is a map
  \(U(F) \to \mathfrak u\);
- `hNcont`: \(v \mapsto \ell^{-1}N(E v)\) is continuous;
- `hNtri`: \(N\) is triangular in the coordinates with linear part
  \(\mathrm{ad}Z|_{\mathfrak u}\): if \(w_j = 0\) for \(d_j \le i\), then
  \(\ell^{-1}N(E(y+w))_k = \ell^{-1}N(E y)_k +
  \ell^{-1}(\mathrm{ad}Z(\ell w))_k\) for \(d_k \le i+1\);
- `hAgr`: \(\ell^{-1}\circ\mathrm{ad}Z|_{\mathfrak u}\circ\ell\) preserves
  each \(W_i\);
- `hK`: \(E^{-1}(U(F)\cap K) = \ell^{-1}(\mathfrak u \cap
  \mathfrak g_{\mathcal O})\).

Its conclusion is the identity of `UnipotentPushforwardStatement`:
\[
\int_{U(F)} \varphi(\mathrm{Ad}(t^{-1})Z - Z)\,du
  = |\det(\mathrm{ad}Z|\mathfrak u)|_F^{-1}\int_{\mathfrak u}\varphi(N)\,dN .
\]

`unipotentPushforwardStatement_of_coordinates` proves
`UnipotentPushforwardStatement` from `hbij` and a hypothesis `hcoord`. For
every \(F\), every affine \(G\) over \(F\) that is connected reductive, every
model `M` with connected reductive special fibre, every \(\chi\) (with the
affineness instances of the Levi and of the unipotent radical), every \(z\)
and every `hu`, `hcoord` provides `LocallyOfFiniteType G.X.hom` and
\(n, d, E, \ell\) and `hNmem` with the properties `hd`, `htrans`, `hNcont`,
`hNtri`, `hAgr` and `hK` above. The hypothesis does not involve the measures,
\(\varphi\) or the determinant condition.

## Proofs

*`lintegral_unipotentPushforward_of_coordinates`.* First the structures used
by the abstract theorem are installed. \(G(F)\) is a topological group
(`rationalPoint_isTopologicalGroup`, which uses `LocallyOfFiniteType`).
\(G(F)\) and \(\mathfrak g\) are Borel spaces, \(\mathfrak g\) has the module
topology, \(F\) is second countable, and \(F^n\) gets its Borel
\(\sigma\)-algebra. The map \(N\colon U(F) \to \mathfrak u\),
\(t \mapsto \mathrm{Ad}(t^{-1})Z - Z\), equals
\(\ell \circ (v \mapsto \ell^{-1}N(Ev)) \circ E^{-1}\). By `hNcont` it is
continuous, hence measurable. Then `lintegral_comp_eq_of_chart` is applied
with \(V = F^n\), \(W\) = `coordFiltration F d`,
\(r = \max_j d_j\) (`Finset.univ.sup d`),
\(A = \mathrm{ad}Z|_{\mathfrak u}\), \(K_U = U(F)\cap K\),
\(K_L = \mathfrak u\cap\mathfrak g_{\mathcal O}\) and the restriction of
\(\varphi\) to \(\mathfrak u\). Its hypotheses are checked as follows:

- \(W_0 = F^n\), because no \(d_j \le 0\) (`hd`);
- \(W_r = 0\), because every \(d_j \le r\);
- \(W\) is decreasing;
- the triangularity conditions `htrans` and `hNtri` of the abstract theorem
  are membership in \(W_{i+1}\), and this is the coordinatewise equalities
  above;
- the condition on \(A\) is `hAgr`;
- the normalizations are `hK`, `hdu` and `hdN`.

*`unipotentPushforwardStatement_of_coordinates`.* Introduce the data of the
statement, obtain the coordinates from `hcoord`, and apply
`lintegral_unipotentPushforward_of_coordinates`.
