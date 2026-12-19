# Triangularity of \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\) in weighted coordinates

The module `Langlands.Endoscopy.Weighted.UnipotentPushforwardTriangular`
proves the properties of the map \(t \mapsto \mathrm{Ad}(t^{-1})Z - Z\) from
\(U(F)\) to \(\mathfrak u\) that
[`UnipotentPushforwardChart`](UnipotentPushforwardChart.md) takes as
hypotheses (`hNmem`, `hNcont`, `hNtri`, `hAgr`). They are the triangularity
statements behind the change of variables of J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, p. 146. In
coordinates of positive \(\mathbb G_m\)-weight on \(U\), the map is
triangular for the weight filtration, and its graded pieces are
\(\mathrm{ad}\,Z\).

Notation follows the statement's page [`UnipotentPushforward`](UnipotentPushforward.md):
`M` is the integral model, \(\chi\) the cocharacter, \(Z\) = `leviLie M χ z`,
\(U(F)\) = `IntegralModel.subgroupFunctorPoints (Dynamic.unipotent λ)`,
\(\mathfrak u\) = `unipotentLie M χ`. The
section variables are polynomial coordinates
\(y_1,\dots,y_n\) on the corepresented dynamic unipotent group \(U_M\) of the
model over \(\mathcal O\) (`hy`: `MvPolynomial.aeval y` is bijective), each
\(y_j\) homogeneous of weight \(d_j > 0\) (`hhom`, `hd`). Write \(E\) =
`subgroupCoordinates M χ hy`, \(F^n \simeq U(F)\), and \(\ell\) =
`lieCoordinates M χ hy`, \(F^n \simeq \mathfrak u\). \(\Theta\) =
`M.modelTransport` identifies points of \(G\) over an \(F\)-algebra \(L\)
with points of the model over \(L\).

## Two infinitesimal directions

`dualLiftF s hs` is the \(F\)-algebra map
\(F[\varepsilon] \to F[\varepsilon][\delta]\) that is the identity on \(F\)
and sends \(\varepsilon\) to an element \(s\) of square zero. `dualTo s hs`
is the same map as a morphism of \(\mathcal O\)-algebras
(`dualTo_apply`, `dualTo_inr`). For \(s = \varepsilon\) it is the inclusion of
constants (`dualTo_eps`). `modelTransport_dualLift` and
`modelTransport_affineMap_dualLift` say that \(\Theta\) commutes with this
change of coefficients.

## The commutator point

- `leviPoint M χ z` is the point \(z_\varepsilon = \Theta(1 + \varepsilon Z)\)
  of the model over \(F[\varepsilon]\). It lies in the centralizer of the
  cocharacter (`leviPoint_mem`) and reduces to \(1\) at \(\varepsilon = 0\)
  (`map_fst_leviPoint`).
- For \(t \in U(F)\), let \(u\) be the corresponding point of \(U_M(F)\)
  (`subgroupMulEquiv`). `commPoint M χ z t` is the point
  \(u^{-1}(z_\varepsilon u z_\varepsilon^{-1})\) of \(U_M(F[\varepsilon])\)
  (`leviComm`), with \(u\) taken as a constant point.
  `modelTransport_smul_sub` says that it is the image under \(\Theta\) of the
  tangent vector \(\mathrm{Ad}(t^{-1})Z - Z\). The proof uses
  \(\mathrm{Ad}(t^{-1})Z - Z = t^{-1}(1+\varepsilon Z)t\,(1+\varepsilon Z)^{-1}\)
  in \(G(F[\varepsilon])\) (`GroupScheme.adjoint_val`).
- The commutator point reduces to \(1\) (`map_fst_commPoint`), so its
  \(y\)-coordinates are \(\varepsilon\) times a vector `commVector M χ y z t`
  of \(F^n\) (`coord_commPoint`, using that \(y_j(1) = 0\)).
  `unipotent_ext` says that points of \(U_M\) with the same
  \(y\)-coordinates agree.
- `unipotentLieEquiv_commVector`:
  `unipotentLieEquiv M χ hy (commVector M χ y z t)` \(= \mathrm{Ad}(t^{-1})Z - Z\).
  Both sides have the same image under \(\Theta\): the left side by
  `modelTransport_unipotentLieEquiv` and `coord_lieKernelPoint`, the right
  side by `modelTransport_smul_sub`.
- Consequently \(\mathrm{Ad}(t^{-1})Z - Z \in \mathfrak u\)
  (`smul_sub_mem_unipotentLie`), and its \(\ell\)-coordinates are
  `commVector M χ y z t` (`lieCoordinates_symm_smul_sub`).

## The bracket in coordinates

`coord_leviComm_bracket`: let \(P\) be a point of \(U_M\) over
\(F[\varepsilon][\delta]\) whose \(y\)-coordinates are \(\delta w\) for some
\(w \in F^n\). Then the commutator \(P^{-1}(z_\varepsilon P z_\varepsilon^{-1})\)
has \(y\)-coordinates \(\varepsilon\delta\,c\), where
\(c = \ell^{-1}[Z, \ell w]\) is the coordinate vector of
\((\mathrm{ad}\,Z|_{\mathfrak u})(\ell w)\). The proof applies
`GroupScheme.Lie.commutator_dualLift` to \(W = \ell w\) in direction
\(\delta\) and \(Z\) in direction \(\varepsilon\):
\[
(1+\delta W)^{-1}(1+\varepsilon Z)(1+\delta W)(1+\varepsilon Z)^{-1}
= 1 + \varepsilon\delta\,[Z, W].
\]
It then transports this identity by \(\Theta\) and computes coordinates with
`coord_lieKernelPoint`. A point \(P\) as in the hypothesis exists for every
\(w\) (`exists_coord_eq_inr_inl`). It is the image of the Lie kernel point
of \(w\) under `dualTo δ`.

## The four properties

- **Weights** (`lieCoordinates_symm_ad_eq_zero`, hypothesis `hAgr`): if
  \(w_j = 0\) whenever \(d_j \le i\), then \(\ell^{-1}[Z, \ell w]_k = 0\)
  whenever \(d_k \le i\). Take \(P\) as above. The commutator of \(P\) with the
  centralizing point \(z_\varepsilon\) again has vanishing coordinates in
  weights \(\le i\) (`coord_leviComm_eq_zero` of
  [`UnipotentLeviCommutator`](../../GroupScheme/Dynamic/UnipotentLeviCommutator.md)),
  and by the bracket lemma these coordinates are \(\varepsilon\delta\,c_k\).
- **Continuity** (`continuous_commVector`, hypothesis `hNcont`): by
  `exists_poly_leviComm`, the \(\varepsilon\)-parts of the coordinates of the
  commutator of \(z_\varepsilon\) with a constant point \(u\) are fixed
  polynomials in the coordinates of \(u\). In the coordinates \(E\),
  \(v \mapsto\) `commVector M χ y z (E v)` is therefore polynomial
  (`subgroupCoordinates_symm_apply`), hence continuous
  (`MvPolynomial.continuous_eval`).
- **Additivity** (`lieCoordinates_symm_ad_add`): \(w \mapsto \ell^{-1}[Z, \ell w]\)
  is additive.
- **Triangularity** (`commVector_subgroupCoordinates_add`, hypothesis
  `hNtri`): if \(w_j = 0\) whenever \(d_j \le i\), then for \(d_k \le i+1\)
  \[
  \texttt{commVector}(E(v+w))_k = \texttt{commVector}(E v)_k + \ell^{-1}[Z,\ell w]_k .
  \]
  Let \(a\) and \(b\) be the points of \(U_M(F)\) with coordinates \(v\) and
  \(v+w\), and \(u' = a^{-1}b\). Triangularity of left translations
  (`symm_mul_apply_add_of_mulEquiv` with `coord_one_y`) gives
  \(y_j(u') = w_j\) for \(d_j \le i+1\). By the cocycle identity for
  commutators (`coord_leviComm_mul`), in weights \(\le i+1\) the commutator
  of \(b\) with \(z_\varepsilon\) has the coordinates of that of \(a\) plus
  those of that of \(u'\). By `coord_leviComm_leadDual`, the latter are read
  off from the commutator of \(z_\varepsilon\) with `leadDual`, the point over
  \(F[\varepsilon][\delta]\) whose coordinates are \(\delta\) times the
  weight-\((i+1)\) part \(w'\) of \(w\). By the bracket lemma they equal
  \(\ell^{-1}[Z, \ell w']_k\). Finally
  \(\ell^{-1}[Z, \ell(w - w')]_k = 0\) for \(d_k \le i+1\) by the weight
  property at \(i+1\), and additivity gives the claim.

`set_option maxHeartbeats 1600000` is used for `modelTransport_affineMap_dualLift`,
`coord_leviComm_bracket` and `commVector_subgroupCoordinates_add`, where Lean
unifies points of \(G\) over \(F[\varepsilon][\delta]\) given in two
presentations.
