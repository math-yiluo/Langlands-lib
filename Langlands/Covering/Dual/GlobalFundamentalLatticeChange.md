# Local–global maps of fundamental extensions along a change of lattice

The module `Langlands.Covering.Dual.GlobalFundamentalLatticeChange` builds homomorphisms from a
local fundamental extension and a local L-group extension to the global ones of
[the global fundamental extension](GlobalFundamentalExtension.md) when the local and global
constructions use different lattices. The lattices are related by a linear map that preserves
the forms. The same module also allows different groups to receive the pushouts. The
local–global maps `fundamentalLocalGlobal` and `lGroupLocalGlobal` of
`Langlands.Covering.Dual.GlobalFundamentalExtension` treat the special case of one lattice
datum, with the local first-twist data equal to the pull-back `D.comap φ` and one group `G`
receiving the pushouts.

Throughout, `D : FirstTwistData A L` has degree \(n\), form \(Q\), submodule \(M\) and pairing
\(h\) on a commutative group \(A\), and `D' : FirstTwistData A' L'` has form \(Q'\), submodule
\(M'\) and pairing \(h'\) ([the first twist](FirstTwist.md)). Write
\(Z=\operatorname{Hom}(L/M,\mathbb C^\times)\) (`D.Character`) and
\(Z'=\operatorname{Hom}(L'/M',\mathbb C^\times)\).

## Maps of pushout–pullback extensions along a homomorphism of kernels

Let `S`, `S'` be central extensions \(1\to Z_0\to E\to A_0\to1\) and
\(1\to Z_0'\to E'\to A_0'\to1\). Let `ζ`, `ζ'` be homomorphisms from \(Z_0\), \(Z_0'\) to the
centres of groups \(G\), \(G'\), and let `ρ : W →* A₀`, `ρ' : W' →* A₀'`. Take a homomorphism
\(f\colon E\to E'\) over \(\beta\colon A_0\to A_0'\) restricting to \(\alpha\colon Z_0\to Z_0'\),
a homomorphism \(\gamma\colon G\to G'\) with \(\gamma\circ\zeta=\zeta'\circ\alpha\), and
\(\iota\colon W\to W'\) with \(\rho'\circ\iota=\beta\circ\rho\).

- `pushoutPullbackMapOfHom S hS ζ ρ S' hS' ζ' ρ' f α γ β ι hinl hright hγ hρ` is the induced
  homomorphism `PushoutPullback S hS ζ ρ →* PushoutPullback S' hS' ζ' ρ'`. It applies
  `pullbackMap` to `centralPushoutMap` and \(\iota\)
  ([maps of extensions](../../GroupTheory/ExtensionFunctoriality.md)).
- `pushoutPullbackMapOfHom_inl`: on the kernels it is \(\gamma\).
- `pushoutPullbackMapOfHom_rightHom`: it covers \(\iota\).
- `pushoutPullbackMapOfHom_kerSplitting`: it carries the canonical splitting \(w\mapsto(1,w)\)
  over \(\operatorname{Ker}\rho\) to the canonical splitting over \(\operatorname{Ker}\rho'\).

`pushoutPullbackMap` of `GlobalFundamentalExtension` is the case \(G=G'\) with the identity
of \(G\).

## Change of lattice on the first twist

Let \(e\colon L\to L'\) be a \(\mathbb Z\)-linear map with \(e(M)\subseteq M'\) (`hM`).

- `D.latticeQuotientMap D' e hM` is the induced homomorphism \(L/M\to L'/M'\), written on
  multiplicative groups (`Submodule.mapQ`); `D.latticeQuotientMap_mk` gives it on classes.
- `D.characterMap D' e hM` is restriction of characters along it, \(\psi\mapsto\psi\circ\bar e\),
  from \(Z'\) to \(Z\) (`D.characterMap_apply`).

Assume further \(Q'(e\,y)=Q(y)\) for \(y\in L\) (`hQ`) and a homomorphism
\(\varphi\colon A'\to A\) with \(h(\varphi a,\varphi b)=h'(a,b)\) (`hφ`).

- `D.characterMap_c₁`: the character map carries the first-twist cocycle of `D'` at
  \((a,b)\) to the cocycle of `D` at \((\varphi a,\varphi b)\). On the class of \(y\in L\) both
  are \(h(\varphi a,\varphi b)^{Q(y)}=h'(a,b)^{Q'(e\,y)}\).
- `D.extensionMap D' e hM φ hQ hφ` is the homomorphism \((\chi,a)\mapsto(\chi\circ\bar e,\varphi a)\)
  from the first twist of `D'` to the first twist of `D`. Its components are given by
  `D.extensionMap_left` and `D.extensionMap_right`. It is the character map on the kernels
  (`D.extensionMap_inclusion`), covers \(\varphi\) (`D.projection_extensionMap`) and commutes
  with the set-theoretic sections \(a\mapsto(1,a)\) (`D.extensionMap_sectionMap`).

## The fundamental extensions

The global data are as in [the global fundamental extension](GlobalFundamentalExtension.md): a
subgroup \(R\) of \(A\) with `trivial` and `skew`, a homomorphism \(j\colon K\to A\) from a
commutative group into \(R\) (`hj`), and an extension `S`, \(1\to K\to E\to L/M\to1\), of
commutative groups. The local data are an extension `Sv`, \(1\to A'\to E_v\to L'/M'\to1\), of
commutative groups and homomorphisms \(\kappa\colon K\to A'\), \(g\colon E\to E_v\) with

- `hinl`: \(g(i(b))=i_v(\kappa\,b)\) for \(b\in K\);
- `hright`: \(g\) lies over \(\bar e\colon L/M\to L'/M'\);
- `hκ`: \(h(j\,b,\varphi a)=h'(\kappa\,b,a)\) for \(b\in K\), \(a\in A'\).

The local fundamental extension is `D'.fundamentalExtension Sv`
([the local construction](FundamentalExtension.md)), formed with the pairing \(h'\) of `D'`.

- `D.secondTwistLatticeChange D' φ R trivial j hj S Sv κ g hinl hκ` is the homomorphism
  \((a,\chi)\mapsto([\varphi a],\chi\circ g)\) from the local second twist to the global one
  (`D.secondTwistLatticeChange_val`). The global condition
  \((\chi\circ g)(i(b))=h(j\,b,\varphi a)\) follows from `hinl`, the local condition
  \(\chi(i_v(c))=h'(c,a)\) and `hκ`.
- `D.fundamentalLatticeChange D' e hM φ hQ hφ R trivial skew j hj S Sv κ g hinl hright hκ` is
  the homomorphism `D'.Fundamental Sv →* D.GlobalFundamental R trivial skew j hj S` given by
  `baerSumMap`. On the first summand it is `D.extensionMap` followed by the quotient map of the
  first twist. On the second summand it is `D.secondTwistLatticeChange`. Both agree with the
  character map on the kernels; for the second summand this uses `hright`. On classes it is
  \([x,(a,\chi)]\mapsto[\overline{\mathrm{extensionMap}(x)},([\varphi a],\chi\circ g)]\)
  (`D.fundamentalLatticeChange_mk`). On the kernels it is the character map
  (`D.fundamentalLatticeChange_inl`), and it covers \(a\mapsto[\varphi a]\)
  (`D.fundamentalLatticeChange_rightHom`).

## The L-group extensions

Let `ζ : D.Character →* Subgroup.center G` and `ζ' : D'.Character →* Subgroup.center G'`, a
homomorphism \(\gamma\colon G'\to G\) with \(\gamma(\zeta'\psi)=\zeta(\psi\circ\bar e)\) (`hγ`),
homomorphisms `ρ : W →* A ⧸ R` and `ρv : Wv →* A'`, and \(\iota\colon W_v\to W\) with
\(\rho(\iota w)=[\varphi(\rho_v w)]\) (`hρ`).

- `D.lGroupLatticeChange … ζ ζ' γ hγ ρ ρv ι hρ` is the homomorphism from the L-group extension
  of `D'` and `Sv` over \(W_v\), with kernel \(G'\), to the global L-group extension of `D` over
  \(W\), with kernel \(G\). It is `pushoutPullbackMapOfHom` applied to
  `D.fundamentalLatticeChange`.
- `D.lGroupLatticeChange_inl`: on the kernels it is \(\gamma\).
- `D.lGroupLatticeChange_rightHom`: it covers \(\iota\).
- `D.lGroupLatticeChange_kerSplitting`: it carries the canonical splitting over
  \(\operatorname{Ker}\rho_v\) to the canonical splitting over \(\operatorname{Ker}\rho\).

## Mathematical origin

Gan and Gao, §13.2, construct the global L-group extension of an adelic cover and draw, for
each place \(v\), a commutative diagram from the local L-group extension over \(W_{k_v}\) to the
global one over \(W_k\), with the identity on the dual group. They remark that the lattices
\(Y_{Q,n}\), \(Y_{Q,n}^{sc}\) and the dual group are defined in the same way over \(k\) and over
\(k_v\). In a formalization the local construction at \(v\) uses the lattices of the pinning
over \(k_v\), so the two sides are related by an identification of lattices and an
identification of dual groups. This module supplies the maps of extensions for such data: the
linear map \(e\) for the lattices and the homomorphism \(\gamma\) for the groups receiving the
pushouts.

The module treats the following as inputs and proves nothing about them:

- the groups \(G\), \(G'\) receiving the pushouts, the homomorphisms \(\zeta\), \(\zeta'\) and
  the homomorphism \(\gamma\colon G'\to G\), which in the source is the identity of the complex
  dual group;
- the groups \(W\), \(W_v\), the homomorphisms \(\rho\), \(\rho_v\) and the homomorphism
  \(\iota\colon W_v\to W\), which in the source are the Weil groups of \(k\) and \(k_v\), the
  maps to \(\mathbb A^\times/k^\times\mathbb A^{\times n}\) and \(k_v^\times/k_v^{\times n}\)
  given by class field theory, and the inclusion \(W_{k_v}\to W_k\).

It constructs no Weil group and no reciprocity map, does not identify \(\gamma\) with the
identity of a dual group and states no compatibility of local and global class field theory.
The local L-group extension is `D'.lGroupExtension Sv ζ' ρv`, the construction of
[the local fundamental extension](FundamentalExtension.md) for the data `D'` and `Sv`.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`). §5.1–5.2,
  printed pp. 212–215 (PDF pp. 230–233), on the local extensions \(E_1\), \(E_2\) and the
  fundamental extension. §13.2, printed pp. 244–245 (PDF pp. 262–263), on the global
  construction and the diagram comparing the local and global L-group extensions.
