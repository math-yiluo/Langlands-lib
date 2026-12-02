# The global fundamental extension and its comparison with the local ones

Gan and Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), §13.2, pp. 244–245, construct the L-group
extension of an adelic cover over a number field \(k\) in three steps.
The retained source is `gan-gao-2018-langlands-weissman-program` with SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.

1. The group \(F^\times/F^{\times n}\) is replaced by
   \(\mathbb A^\times/k^\times\mathbb A^{\times n}\). The cocycle
   \(c_1(a,b)(y)=(a,b)_n^{Q(y)}\) of the global Hilbert symbol defines an
   extension \(E_1'\) of \(\mathbb A^\times/\mathbb A^{\times n}\); since
   \(c_1\) is trivial on \(k^\times\times k^\times\) it splits canonically
   over the image of \(k^\times\), and \(E_1\) is the quotient of \(E_1'\) by
   the image of \(k^\times\) under that splitting.
2. The extension \(E_2\) is obtained by applying
   \(\operatorname{Hom}(-,\mathbb C^\times)\) to an extension of
   \(Y_{Q,n}/Y_{Q,n}^{sc}\) by \(k^\times/k^{\times n}\) and pulling back
   along
   \(\mathbb A^\times/k^\times\mathbb A^{\times n}\to
   \operatorname{Hom}(k^\times/k^{\times n},\mathbb C^\times)\).
3. The Baer sum \(E=E_1+E_2\), pushed out to the dual group and pulled back
   to the global Weil group \(W_k\), fits into a commutative diagram with the
   local L-group extension over \(W_{k_v}\) for each place \(v\).

This module carries out these steps for abstract inputs, in the same
generality as [the local fundamental extension](FundamentalExtension.md):
first-twist data `D : FirstTwistData A L` on a commutative group \(A\)
([the first twist](FirstTwist.md)) with degree \(n\), quadratic form \(Q\),
submodule \(M\) and pairing \(h\), a subgroup \(R\) of \(A\), and the
hypotheses

- `trivial`: \(h(r,s)=1\) for \(r,s\in R\);
- `skew`: \(h(b,a)=h(a,b)^{-1}\) for \(a,b\in A\).

In the situation of the source, \(A=\mathbb A^\times/\mathbb A^{\times n}\),
\(R\) is the image of \(k^\times\), \(h\) is the global Hilbert symbol
composed with an embedding \(\mu_n(k)\hookrightarrow\mathbb C^\times\), and
`trivial` follows from the product formula. Write
\(Z=\operatorname{Hom}(L/M,\mathbb C^\times)\) (`D.Character`).

## Maps of pushout–pullback extensions

Let `S`, `S'` be central extensions \(1\to Z\to E\to A\to 1\) and
\(1\to Z'\to E'\to A'\to 1\), let `ζ`, `ζ'` be homomorphisms from \(Z\), \(Z'\)
to the centre of one group \(G\), and let `ρ : W →* A`, `ρ' : W' →* A'`. Let
\(f\colon E\to E'\) be a homomorphism of extensions over
\(\beta\colon A\to A'\) restricting to \(\alpha\colon Z\to Z'\), with
\(\zeta'\circ\alpha=\zeta\), and let \(\iota\colon W\to W'\) satisfy
\(\rho'\circ\iota=\beta\circ\rho\).

- `pushoutPullbackMap S hS ζ ρ S' hS' ζ' ρ' f α β ι hinl hright hζ hρ` is the
  induced homomorphism
  `PushoutPullback S hS ζ ρ →* PushoutPullback S' hS' ζ' ρ'`. It applies
  `pullbackMap` to the map of central pushouts with the identity on \(G\)
  and to \(\iota\). [Maps of extensions](../../GroupTheory/ExtensionFunctoriality.md)
- `pushoutPullbackMap_inl`: it is the identity on the kernel \(G\).
- `pushoutPullbackMap_rightHom`: it covers \(\iota\).
- `pushoutPullbackMap_kerSplitting`: it carries the canonical splitting
  \(w\mapsto(1,w)\) over \(\operatorname{Ker}\rho\) to the canonical splitting
  over \(\operatorname{Ker}\rho'\).

Together these say that the map is a morphism from the extension
\(1\to G\to\cdot\to W\to1\) to the extension \(1\to G\to\cdot\to W'\to1\) over
\(\iota\), which is the shape of the diagram in item 3.

## Pulling back first-twist data

For a homomorphism \(\varphi\colon A'\to A\) of commutative groups:

- `D.comap φ` is the first-twist data on \(A'\) with the same \(n\), \(Q\),
  \(M\) and the pairing \((a,b)\mapsto h(\varphi a,\varphi b)\)
  (`D.comap_pairing`).
- `D.comapExtension φ` is the homomorphism \((\chi,a)\mapsto(\chi,\varphi a)\)
  from the first twist of `D.comap φ` to the first twist of `D`. It is the
  identity on \(Z\) (`D.comapExtension_inclusion`), covers \(\varphi\)
  (`D.projection_comapExtension`) and commutes with the set-theoretic
  sections \(a\mapsto(1,a)\) (`D.comapExtension_sectionMap`).

## The global extensions \(E_1\), \(E_2\) and \(E\)

- `D.quotientFirstTwist R trivial skew` is \(E_1\): the group
  `D.QuotientExtension R trivial skew`
  ([quotient of the first twist](FirstTwistQuotient.md)), the quotient of the
  first twist by the lifted copy \(\{(1,r):r\in R\}\) of \(R\), as a
  `GroupExtension` of \(A/R\) by \(Z\). It is central
  (`D.quotientFirstTwist_central`) since the group is commutative. Skewness
  of \(h\) and the order-two bound on the values of \(c_1\) give symmetry
  of \(c_1\), which makes the first twist and its quotient commutative.
- `D.quotientPairing R trivial j hj`, for a homomorphism \(j\colon K\to A\)
  from a commutative group with values in \(R\), is the pairing
  \(K\times A/R\to\mathbb C^\times\) given by \((b,[a])\mapsto h(j(b),a)\)
  (`D.quotientPairing_mk`). It is well defined because \(h\) is trivial on
  \(R\times R\). In the source \(K=k^\times/k^{\times n}\), \(j\) is the
  diagonal map, and the pairing yields the map
  \(\mathbb A^\times/k^\times\mathbb A^{\times n}\to
  \operatorname{Hom}(k^\times/k^{\times n},\mathbb C^\times)\) of item 2
  with the same argument order as the local character \(b\mapsto(b,a)_n\)
  of §5.2, equation (5.2), p. 215.
- `D.globalSecondTwist R trivial j hj S` is \(E_2\), for an extension `S`,
  \(1\to K\to E\to L/M\to 1\), of commutative groups: the extension
  `secondTwistOfPairing S (D.quotientPairing R trivial j hj)`
  ([the second twist](SecondTwist.md)) of \(A/R\) by \(Z\). Its points are
  the pairs \(([a],\chi)\) with \(\chi\) a character of \(E\) such that
  \(\chi(i(b))=h(j(b),a)\) for all \(b\in K\). It is central
  (`D.globalSecondTwist_central`).
- `D.GlobalFundamental R trivial skew j hj S` and
  `D.globalFundamentalExtension R trivial skew j hj S` are the Baer sum
  \(E=E_1+E_2\) (`BaerSum`, `baerSumExtension`) and its extension of \(A/R\)
  by \(Z\), which is central (`D.globalFundamentalExtension_central`). Any
  two of its points commute (`D.globalFundamental_commute`, by
  `baerSum_commute`).
- `D.globalFundamentalMk R trivial skew j hj S e a χ he hχ` is the class of
  the pair of the image in \(E_1\) of a point \(e\) of the first twist over
  \(a\in A\), and \(([a],\chi)\in E_2\). Every point is such a class
  (`D.globalFundamentalMk_surjective`), classes multiply coordinatewise
  (`D.globalFundamentalMk_mul`), and the projection of the class is \([a]\)
  (`D.globalFundamentalExtension_rightHom_mk`).
  `D.globalFundamentalMk_congr` replaces the three data by equal ones.
- `D.globalFundamentalMk_inclusion_mul`: for \(\psi\in Z\) the classes
  \([\psi e,([a],\chi)]\) and \([e,([a],(\psi\circ p)\chi)]\) are equal, where
  \(p\colon E\to L/M\) is the projection of `S`.
- `D.globalFundamentalMk_sectionMap_eq_one`: for \(r\in R\) the class of
  \((1,r)\) and \(([r],1)\) is trivial, because \((1,r)\) lies in the subgroup
  divided out in \(E_1\) and \([r]=1\) in \(A/R\).

## Splittings

`D.globalFundamentalSplitting R trivial skew j hj S χ hχ hmul hR` splits
the global fundamental extension. Its value on the class of \(a\in A\)
is given by `D.globalFundamentalSplitting_mk` as

\[
[\overline{(1,a)},([a],\tilde\chi_a)],
\]

where \(\overline{(1,a)}\) is the image of \((1,a)\) in \(E_1\). The inputs
are characters \(\tilde\chi_a\) of \(E\), \(a\in A\), satisfying

\[
\tilde\chi_a(i(b))=h(j(b),a),\qquad
\tilde\chi_{ab}=(c_1(a,b)\circ p)\cdot\tilde\chi_a\,\tilde\chi_b,\qquad
\tilde\chi_r=1\ \text{for } r\in R .
\]

The first condition places each pair in the fiber product. The second
makes the resulting map on \(A\) multiplicative by `D.sectionMap_mul` and
`D.globalFundamentalMk_inclusion_mul`. The third gives the value at the
identity and makes the map trivial on \(R\) by
`D.globalFundamentalMk_sectionMap_eq_one`, so it descends to \(A/R\).
Its composite with the projection sends \([a]\) to \([a]\). This adapts the
sufficiency direction of the local criterion of Gan–Gao §6.1, pp. 218–219.
The condition on \(R\) corresponds to triviality on the rational points
for the genuine automorphic character in §13.3, p. 245.

## The global L-group extension

For a homomorphism `ζ` from \(Z\) to the centre of a group \(G\) and a
homomorphism `ρ : W →* A ⧸ R`,
`D.globalLGroupExtension R trivial skew j hj S ζ ρ` is the extension of \(W\)
by \(G\) obtained from the global fundamental extension by
`pushoutPullbackExtension`, and
`D.globalLGroupKerSplitting R trivial skew j hj S ζ ρ` is its canonical
splitting \(w\mapsto(1,w)\) over the kernel of \(\rho\)
(`D.globalLGroupExtension_rightHom_kerSplitting`). In the source \(G\) is
the dual group, \(W=W_k\), and the kernel is
\(W_{k,n}=\operatorname{Ker}(W_k\to k^\times\mathbb A^{\times n}\backslash
\mathbb A^\times)\) (§13.3).

## Local–global comparison

The local data are a homomorphism \(\varphi\colon A_v\to A\) of commutative
groups, an extension `Sv`, \(1\to A_v\to E_v\to L/M\to1\), of commutative
groups, and homomorphisms \(\kappa\colon K\to A_v\) and \(g\colon E\to E_v\)
such that

- `hinl`: \(g(i(b))=i_v(\kappa(b))\) for \(b\in K\);
- `hright`: \(g\) covers the identity of \(L/M\);
- `hκ`: \(h(j(b),\varphi(a))=h(\varphi(\kappa(b)),\varphi(a))\) for
  \(b\in K\), \(a\in A_v\).

In the source \(A_v=k_v^\times/k_v^{\times n}\), \(\varphi\) is the inclusion
of the ideles supported at \(v\), \(\kappa\) is induced by
\(k^\times\to k_v^\times\), and `hκ` holds because the global Hilbert symbol
of a rational element with an idele supported at \(v\) is the local symbol at
\(v\). The local fundamental extension is the one attached to `D.comap φ` and
`Sv` by [the local construction](FundamentalExtension.md).

- `D.secondTwistLocalGlobal R trivial j hj S φ Sv κ g hinl hκ` is the
  homomorphism \((a,\chi)\mapsto([\varphi a],\chi\circ g)\) from the local
  second twist to the global one (`D.secondTwistLocalGlobal_val`). The
  condition \((\chi\circ g)(i(b))=h(j(b),\varphi a)\) follows from `hinl`,
  the local condition \(\chi(i_v(\kappa b))=h(\varphi\kappa b,\varphi a)\) and
  `hκ`.
- `D.fundamentalLocalGlobal R trivial skew j hj S φ Sv κ g hinl hright hκ` is
  the homomorphism `(D.comap φ).Fundamental Sv →* D.GlobalFundamental …`
  given by `baerSumMap` from the composite of `D.comapExtension φ` with the
  quotient map on the first summand and `D.secondTwistLocalGlobal` on the
  second. On classes it is
  \([e,(a,\chi)]\mapsto[\varphi_*e,([\varphi a],\chi\circ g)]\)
  (`D.fundamentalLocalGlobal_mk`). It is the identity on \(Z\)
  (`D.fundamentalLocalGlobal_inl`) and covers \(a\mapsto[\varphi a]\)
  (`D.fundamentalLocalGlobal_rightHom`).
- `D.lGroupLocalGlobal … ζ ρ ρv ι hρ`, for `ρv : Wv →* Av` and a homomorphism
  \(\iota\colon W_v\to W\) with \(\rho(\iota w)=[\varphi(\rho_v w)]\), is the
  homomorphism from the L-group extension of `D.comap φ` over \(W_v\) to the
  global L-group extension over \(W\) given by `pushoutPullbackMap`. It is
  the identity on \(G\) (`D.lGroupLocalGlobal_inl`), covers \(\iota\)
  (`D.lGroupLocalGlobal_rightHom`), and carries the canonical splitting over
  \(\operatorname{Ker}\rho_v\) to the canonical splitting over
  \(\operatorname{Ker}\rho\) (`D.lGroupLocalGlobal_kerSplitting`). The kernel
  and projection equations give the two squares of the diagram in item 3.
