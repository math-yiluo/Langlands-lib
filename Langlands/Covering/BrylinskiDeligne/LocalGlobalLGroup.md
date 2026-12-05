# From the local L-group at a place to the global L-group

The module `Langlands.Covering.BrylinskiDeligne.LocalGlobalLGroup` builds homomorphisms from
the fundamental extension and the L-group extension of a base-changed lattice datum to the
global fundamental extension and the global L-group extension of the original datum. It first
does this for an arbitrary field extension \(K/k\) and abstract global data, then for the
completion \(K_v\) of a number field \(K\) at a place \(v\). The maps are instances of the
lattice-change maps of [the generic module](../Dual/GlobalFundamentalLatticeChange.md). The
base change of the lattice datum and of the lattice extension (5.1) of Gan–Gao is that of
[the base-change module](LatticeDatumBaseChange.md).

Throughout, \(p\) is a split pinning over a field \(k\), `pK : p.BaseChange K` a base change of
it along a field extension \(K/k\), `Q : WeylInvariantQuadraticForm p` with base change
\(Q_K\) = `Q.baseChange pK`, and \(n>0\). The lattices \(Y_{Q,n}\supseteq Y_{Q,n}^{sc}\) are
`congruenceLattice (polarization Q.form) n` and `modifiedCorootLattice Q n`, and
\(Y'_{Q_K,n}\supseteq Y'^{sc}_{Q_K,n}\) are the same lattices for \(Q_K\) and the pinning
`pK.pinning` over \(K\). `congruenceLatticeBaseChange pK Q n` is the identification
\(Y_{Q,n}\simeq Y'_{Q_K,n}\) of [the base-change module](LatticeDatumBaseChange.md).

## The lattice quotients

- `modifiedCorootLattice_le_comap_baseChange`: the identification maps \(Y_{Q,n}^{sc}\) into
  \(Y'^{sc}_{Q_K,n}\) (from `map_modifiedCorootLattice`).
- `congruenceQuadraticForm_baseChange`: it carries the restriction of \(Q\) to the restriction
  of \(Q_K\) (from `WeylInvariantQuadraticForm.baseChange_form_cocharacterEquiv`).
- `latticeQuotientCharacterBaseChange pK Q n` is restriction of characters along
  \(Y_{Q,n}/Y_{Q,n}^{sc}\simeq Y'_{Q_K,n}/Y'^{sc}_{Q_K,n}\) (`latticeQuotientBaseChangeHom`),
  from the characters of the base-changed quotient to those of the original one
  (`latticeQuotientCharacterBaseChange_apply`). It is bijective
  (`latticeQuotientCharacterBaseChange_bijective`): restriction along the inverse
  identification is an inverse.
- `latticeQuotientMap_baseChange` and `characterMap_baseChange`: for the first-twist data
  `firstTwistDataOn Q n h hpow` (any pairing \(h\) on any commutative group) and
  `firstTwistData Q_K n h_v`, the generic maps `latticeQuotientMap` and `characterMap` formed
  with the identification are `latticeQuotientBaseChangeHom` and
  `latticeQuotientCharacterBaseChange`.

## Field extensions

Take the data of a global fundamental extension of a lattice datum `𝔈 : LatticeDatum p Q E` over
\(k\) ([global fundamental extension](GlobalFundamentalExtension.md)): a commutative group
\(A\), a bimultiplicative pairing \(h\) on \(A\) with \(n\)-torsion values in
\(\mathbb C^\times\) (`hpow`), skew (`skew`) and trivial on a subgroup \(R\) (`trivial`), and a
homomorphism \(j\colon k^\times/k^{\times n}\to A\) with values in \(R\) (`hj`). The local data
are a pairing \(h_v\) on \(K^\times/K^{\times n}\) and a homomorphism
\(\varphi\colon K^\times/K^{\times n}\to A\) with

- `hφ`: \(h(\varphi a,\varphi b)=h_v(a,b)\);
- `hκ`: \(h(j\,b,\varphi a)=h_v(b_K,a)\) for \(b\in k^\times/k^{\times n}\), where \(b_K\) is
  the image of \(b\) under `unitsModPowMap k K n`.

The base-changed datum is `𝔈.baseChange pK`, and its fundamental extension
`fundamentalExtension (𝔈.baseChange pK) n hv` is formed with \(h_v\).

- `LatticeDatum.rightHom_secondTwistLatticeBaseChange_eq_latticeQuotientMap`: the homomorphism
  `secondTwistLatticeBaseChange` of the lattice extensions (5.1) lies over the generic
  `latticeQuotientMap` of the identification; this is `rightHom_secondTwistLatticeBaseChange`
  combined with `latticeQuotientMap_baseChange`.
- `LatticeDatum.fundamentalLocalGlobal` is the homomorphism
  `Fundamental (𝔈.baseChange pK) n hv →* GlobalFundamental 𝔈 n h hpow R trivial skew j hj`. It is
  `FirstTwistData.fundamentalLatticeChange` with \(e\) the identification
  \(Y_{Q,n}\simeq Y'_{Q_K,n}\), \(\kappa\) the map \(k^\times/k^{\times n}\to K^\times/K^{\times
  n}\), and \(g\) the map `secondTwistLatticeBaseChange` of the lattice extensions (5.1).
- `LatticeDatum.fundamentalLocalGlobal_inl`: on the character groups it is
  `latticeQuotientCharacterBaseChange`.
- `LatticeDatum.fundamentalLocalGlobal_rightHom`: it covers \(a\mapsto[\varphi a]\in A/R\).

For the L-group extensions take homomorphisms `ζ` and `ζv` from the two character groups to the
centres of groups \(H\) and \(H_v\), a homomorphism \(\theta\colon H_v\to H\) with
\(\theta(\zeta_v\psi)=\zeta(\text{latticeQuotientCharacterBaseChange}\ \psi)\) (`hθ`),
homomorphisms \(\rho\colon W\to A/R\) and \(\rho_v\colon W_v\to K^\times/K^{\times n}\), and
\(\tau\colon W_v\to W\) with \(\rho(\tau w)=[\varphi(\rho_v w)]\) (`hρ`).

- `LatticeDatum.characterMap_compatible_baseChange` restates `hθ` with the generic character
  map.
- `LatticeDatum.lGroupLocalGlobal` is the homomorphism from
  `LGroup (𝔈.baseChange pK) n hv ζv ρv` ([the L-group extension](FundamentalExtension.md) of the
  base-changed datum over \(W_v\), with kernel \(H_v\)) to
  `GlobalLGroup 𝔈 n h hpow R trivial skew j hj ζ ρ` (over \(W\), with kernel \(H\)).
- `LatticeDatum.lGroupLocalGlobal_inl`: on the kernels it is \(\theta\).
- `LatticeDatum.lGroupLocalGlobal_rightHom`: it covers \(\tau\).
- `LatticeDatum.lGroupLocalGlobal_kerSplitting`: it carries the canonical splitting over
  \(\operatorname{Ker}\rho_v\) to the canonical splitting over \(\operatorname{Ker}\rho\).

## Number fields

Let \(K\) be a number field with a primitive \(n\)-th root of unity (`hζ`), `ε : rootsOfUnity n K
→* ℂˣ`, and \(v\) a place of \(K\) (`NumberFieldPlace K`, finite or infinite), with completion
\(K_v\) = `placeCompletion K v`. The global data are those of
[the number-field global L-group](NumberFieldGlobalLGroup.md): \(A=\mathbb A_K^\times/\mathbb
A_K^{\times n}\), the idelic Hilbert pairing through \(\varepsilon\), \(R\) the image of the
principal map and \(j\) the principal map. The local data are the Hilbert pairing of \(K_v\)
through \(\varepsilon\) (`placeComplexHilbertPairing`) and \(\varphi\) the inclusion
`singlePlaceIdeleModPow v` of \(K_v^\times/K_v^{\times n}\) at \(v\).

- `principalPlaceModPow_eq_unitsModPowMap`: the map \(K^\times/K^{\times n}\to
  K_v^\times/K_v^{\times n}\) of `NumberFieldIdelicHilbert` is `unitsModPowMap K K_v n`.
- `ideleComplexHilbertPairing_singlePlace` (hypothesis `hφ`): the idelic pairing of two classes
  supported at \(v\) is the local pairing (`ideleComplexHilbertPairing_comp_singlePlace`).
- `ideleComplexHilbertPairing_principal_singlePlace` (hypothesis `hκ`): the idelic pairing of a
  principal class \(b\) and a class \(a\) supported at \(v\) is the local pairing of the image
  of \(b\) in \(K_v^\times/K_v^{\times n}\) and \(a\)
  (`ideleHilbertPairingModPow_principal_singlePlace`).
- `numberFieldFundamentalLocalGlobal n hζ ε v 𝔈 pK`, for a base change `pK` of the pinning to
  \(K_v\), is the homomorphism from the fundamental extension of `𝔈.baseChange pK` with the
  local Hilbert pairing to `NumberFieldGlobalFundamental 𝔈 n hζ ε`. On the character groups it
  is `latticeQuotientCharacterBaseChange` (`numberFieldFundamentalLocalGlobal_inl`), and it covers
  the inclusion \(K_v^\times/K_v^{\times n}\to\mathbb A_K^\times/K^\times\mathbb A_K^{\times
  n}\) at \(v\) (`numberFieldFundamentalLocalGlobal_rightHom`).
- `numberFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ` is the homomorphism from the
  L-group extension of `𝔈.baseChange pK` over \(W_v\), with kernel \(H_v\), to
  `NumberFieldGlobalLGroup 𝔈 n hζ ε ρ`, whose kernel is the complex dual group
  `DualGroupPoints Q n` with the pushout `dualCentreCharacter Q n`. Here
  \(\theta\colon H_v\to\) `DualGroupPoints Q n` must satisfy
  \(\theta(\zeta_v\psi)=\) `dualCentreCharacter Q n (latticeQuotientCharacterBaseChange ψ)`, and
  \(\rho(\tau w)\) must be the class of the inclusion at \(v\) of \(\rho_v w\). On the kernels
  it is \(\theta\) (`numberFieldLGroupLocalGlobal_inl`), and it covers \(\tau\)
  (`numberFieldLGroupLocalGlobal_rightHom`).

## Mathematical origin and scope

Gan and Gao, §13.2, define the global L-group extension of the adelic cover in the same way as
the local one. The base \(F^\times/F^{\times n}\) is replaced by \(\mathbb A^\times/k^\times
\mathbb A^{\times n}\), and \(E_2\) is built from the extension of \(Y_{Q,n}/Y_{Q,n}^{sc}\) by
\(k^\times/k^{\times n}\). For each place \(v\) they draw a commutative diagram from the local
L-group extension \({}^LG_v\) over \(W_{k_v}\) to the global one \({}^LG_{\mathbb A}\) over
\(W_k\), equal to the identity on the dual group. They note that the lattices and the dual group
are the same over \(k\) and over \(k_v\) because the group is split. This module gives the
homomorphisms of this diagram at the level of the fundamental extensions and of their pushouts
and pull-backs. The local side is the construction for the base-changed datum over \(K_v\). The
local and global lattices are identified by the base change of the pinning. The compatibility of
the local and global Hilbert symbols comes from the definition of the idelic symbol as a
product of local symbols.

The module treats the following as inputs and proves nothing about them:

- the homomorphism \(\theta\) between the groups receiving the pushouts, which in the source is
  the identity of the dual group;
- the Weil groups \(W_v\), \(W\), the maps \(\rho_v\), \(\rho\) and the homomorphism \(\tau\),
  which in the source come from the reciprocity maps of local and global class field theory
  and the inclusion \(W_{k_v}\to W_k\).

It does not identify `LGroup (𝔈.baseChange pK) n hv ζv ρv` with the local L-group of
`LocalLGroup` or `ArchimedeanLGroup` formed over a field presented differently, and it states no
compatibility of local and global reciprocity.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`). §5.1–5.2,
  printed pp. 212–215 (PDF pp. 230–233), on \(Y_{Q,n}\), \(Y_{Q,n}^{sc}\), the extension (5.1)
  and the local fundamental extension. §13.1–13.2, printed pp. 243–245 (PDF pp. 261–263), on the
  adelic cover, the global L-group extension and the diagram for each place.
