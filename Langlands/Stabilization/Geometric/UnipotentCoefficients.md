# Unipotent coefficients

The source is James Arthur, *A stable trace formula III. Proof of the main
theorems* (`arthur-stable-trace-formula-III`), §2, pp. 15–16, together with
the elliptic objects of *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), §2, pp. 30–32 and §8, pp. 108–109.

Arthur fixes finite sets of places \(V\subseteq S\) and a test \(f\) on
\(G_V\). He denotes by the subscript "unip" the unipotent variant of any
object of [I, §8] with the subscript "ell". Thus \(\Gamma_{\rm unip}(G,V,\zeta)\)
is the set of elements of \(\Gamma_{\rm ell}(G,V,\zeta)\) whose semisimple
part is trivial, and (2.1)–(2.3) are the unipotent variants of
[I, (8.4)–(8.9)].

The objects used are the following. The bases `DistributionBasis` with their
subsets `Γell` and `Γunip` are in
`Langlands.Stabilization.Geometric.DistributionBasis`, and the coefficient
families `CoefficientFamilies` with `aEll`, `aEndEll`, `bEll`, `ΓEell`,
`ΔEell` and `Δell` are in `Langlands.Stabilization.Geometric.CoefficientFamilies`.
The products `UnramifiedProduct`, the set `UnramifiedProduct.ellipticClasses`
(Arthur's \(K^V_{\rm ell}(G,S)\)), the single-index convention
`UnramifiedProduct.Indexed`, the unramified orbital integrals
`UnramifiedProduct.unramifiedOrbital` and `Indexed.stableUnramifiedOrbital`
(Arthur's \(r^G(k)\) and \(r^G(\ell)\)) and the elliptic coefficients
`Indexed.aEllS`, `Indexed.aEndEllS`, `Indexed.bEllS` of (8.4), (8.6), (8.7)
are in `Langlands.Stabilization.Geometric.UnramifiedProduct` and
`Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients`.

## Unipotent index sets at \(V\)

- `DistributionBasis.ΓellUnip` is \(\Gamma_{\rm unip}(G,V,\zeta)\), the
  intersection of `Γell` (the elliptic set \(\Gamma_{\rm ell}(G,V,\zeta)\) of
  [I, p. 30]) with `Γunip` (elements whose semisimple part is the class of
  the identity).
- `DistributionBasis.ΔEunip` is the set of elements of the extended
  endoscopic basis whose stable semisimple part contains the class of the
  identity. An element of the extended basis lies over a stable part, which
  is a set of semisimple classes, so this is the condition "trivial
  semisimple part" for that basis.
- For a coefficient family `C` on the basis, `CoefficientFamilies.ΓEunip`,
  `CoefficientFamilies.ΔEunip` and `CoefficientFamilies.Δunip` are
  \(\Gamma^{\mathcal E}_{\rm unip}(G,V,\zeta)\),
  \(\Delta^{\mathcal E}_{\rm unip}(G,V,\zeta)\) and
  \(\Delta_{\rm unip}(G,V,\zeta)\): the intersections of `C.ΓEell`,
  `C.ΔEell` and `C.Δell` with the unipotent sets above.

## Unramified classes and coefficients

Let `P : UnramifiedProduct DV DS` give the products \(\gamma\times k\) of
basis elements for \(V\) with bounded classes \(k\in K(G^V_S)\), let
`I : P.Indexed` be the single-index convention, `C` a coefficient family on
the basis for \(S\), and `u` a test on \(G^V_S\) (the unit \(u^V_S\) in
Arthur's setting).

- `UnramifiedProduct.unipotentClasses` is \(K^V_{\rm unip}(G,S)\): the classes
  \(k\) such that \(\gamma\times k\) involves an element of
  \(\Gamma_{\rm unip}(G,S,\zeta)\) for some \(\gamma\). It is the unipotent
  variant of \(K^V_{\rm ell}(G,S)\) [I, p. 31].
- `Indexed.endoscopicUnipotentClasses C` is \(K^{V,\mathcal E}_{\rm unip}(G,S)\),
  the classes \(k\) with \(\gamma k\in\Gamma^{\mathcal E}_{\rm unip}(G,S,\zeta)\)
  for some \(\gamma\), and `Indexed.endoscopicStableUnipotentClasses C` is
  \(L^{V,\mathcal E}_{\rm unip}(G,S)\), the elements \(\ell\) with
  \(\delta\ell\in\Delta^{\mathcal E}_{\rm unip}(G,S,\zeta)\) for some
  \(\delta\). These are the unipotent variants of the sets of [I, pp. 108–109].
- The coefficients are
  \[
  a^G_{\rm unip}(\alpha,S)=\sum_{k\in K^V_{\rm unip}(G,S)}a^G_{\rm ell}(\alpha\times k)\,r^G(k),\qquad
  a^{G,\mathcal E}_{\rm unip}(\alpha,S)=\sum_{k\in K^{V,\mathcal E}_{\rm unip}(G,S)}a^{G,\mathcal E}_{\rm ell}(\alpha\times k)\,r^G(k),
  \]
  \[
  b^G_{\rm unip}(\beta,S)=\sum_{\ell\in L^{V,\mathcal E}_{\rm unip}(G,S)}b^G_{\rm ell}(\beta\times\ell)\,r^G(\ell)
  \]
  as `Indexed.aUnipS`, `Indexed.aEndUnipS` and `Indexed.bUnipS` (the last for
  quasisplit \(G\)). They are the formulas of STF III, pp. 15–16.
- The linear forms are
  \[
  I_{\rm unip}(f,S)=\sum_{\alpha\in\Gamma_{\rm unip}(G,V,\zeta)}a^G_{\rm unip}(\alpha,S)f_G(\alpha),\qquad
  I^{\mathcal E}_{\rm unip}(f,S)=\sum_{\alpha\in\Gamma^{\mathcal E}_{\rm unip}(G,V,\zeta)}a^{G,\mathcal E}_{\rm unip}(\alpha,S)f_G(\alpha),
  \]
  \[
  S^G_{\rm unip}(f,S)=\sum_{\beta\in\Delta^{\mathcal E}_{\rm unip}(G,V,\zeta)}b^G_{\rm unip}(\beta,S)f^{\mathcal E}_G(\beta)
  \]
  as `Indexed.unipotentForm`, `Indexed.endoscopicUnipotentForm` and
  `Indexed.stableUnipotentForm`. The extended sets at \(V\) come from a
  second coefficient family `CV` on the basis for \(V\).

All sums are `finsum`, which is zero when the support is infinite. Arthur's
sums are finite; finiteness is not proved in this module.

Arthur defines \(I^{\mathcal E}_{\rm unip}(f,S)\) and \(S^G_{\rm unip}(f,S)\)
inductively by
\(I^{\mathcal E}_{\rm unip}(f,S)=\sum_{G'}\iota(G,G')\hat S^{\widetilde G'}_{\rm unip}(f',S)+\varepsilon(G)S^G_{\rm unip}(f,S)\),
with \(I^{\mathcal E}_{\rm unip}=I_{\rm unip}\) for quasisplit \(G\), and
obtains (2.2) and (2.3) from the unipotent variant of [I, Lemma 7.2]. In the
Library the endoscopic and stable elliptic coefficients
`CoefficientFamilies.aEndEll` and `CoefficientFamilies.bEll` are already the
coordinates that [I, Lemma 7.2] attaches to that inductive construction. This
module defines \(I^{\mathcal E}_{\rm unip}\) and \(S^G_{\rm unip}\) by the
expansions (2.2) and (2.3) in those coefficients. It does not state the
inductive formula for them.

The translated forms \(I_{z,\rm unip}(f,S)\) and their analogues are not in
this module.
