# From the L-group at a place of a function field to the global L-group

Let \(F\) be a function field over a finite field \(k\), \(n>0\) with a primitive \(n\)-th root
of unity in \(F\) (`hζ : (primitiveRoots n F).Nonempty`), `ε : rootsOfUnity n F →* ℂˣ` an
arbitrary homomorphism (not assumed injective), and `v : AlgebraicCurve.Place k F` a place of
\(F\) with completion \(F_v\) = `curvePlaceCompletion v`. The three identities of the next section
hold for \(k\) and \(F\) in any universe; the extensions are stated for `k F : Type`, the
setting of `FunctionFieldGlobalFundamental` and `FunctionFieldGlobalLGroup`. The module
`Langlands.Covering.BrylinskiDeligne.FunctionFieldLocalGlobalLGroup` instantiates the
local–global homomorphisms of [the generic module](LocalGlobalLGroup.md) for the field extension
\(F_v/F\), with the global data of [the function-field global L-group](FunctionFieldGlobalLGroup.md).
It is the function-field counterpart of the number-field section of `LocalGlobalLGroup`.

The global data are \(A=\mathbb A_F^\times/\mathbb A_F^{\times n}\) (`CurveIdelesModPow k F n`),
the idelic Hilbert pairing through \(\varepsilon\) (`curveIdeleComplexHilbertPairing k F n hζ ε`),
\(R\) the image of the principal map and \(j\) the principal map
`curvePrincipalIdeleModPow k F n`. The local data are the Hilbert pairing of \(F_v\) through
\(\varepsilon\) (`curvePlaceComplexHilbertPairing k F n hζ ε v`) and \(\varphi\) the inclusion
`curveSinglePlaceIdeleModPow v` of \(F_v^\times/F_v^{\times n}\) at \(v\), which inserts a class
at \(v\) and \(1\) at every other place.

## The two compatibilities

- `curvePrincipalPlaceModPow_eq_unitsModPowMap`: the map \(F^\times/F^{\times n}\to
  F_v^\times/F_v^{\times n}\) of `FunctionFieldIdelicHilbert` (`curvePrincipalPlaceModPow v`)
  is `unitsModPowMap F F_v n`, the map induced by \(F\to F_v\). Both send the class of a unit
  \(a\) to the class of its image (`curvePrincipalPlaceModPow_mk`, `unitsModPowMap_mk`).
- `curveIdeleComplexHilbertPairing_singlePlace` (hypothesis `hφ` of the generic construction):
  the idelic pairing of two classes supported at \(v\) is the local pairing at \(v\)
  (`curveIdeleComplexHilbertPairing_comp_singlePlace`).
- `curveIdeleComplexHilbertPairing_principal_singlePlace` (hypothesis `hκ`): the idelic pairing
  of a principal class \(b\) and a class \(a\) supported at \(v\) is the local pairing of the
  image of \(b\) in \(F_v^\times/F_v^{\times n}\) and \(a\). This is
  `curveIdeleHilbertPairingModPow_principal_singlePlace` followed by \(\varepsilon\), with the
  previous identification of the map to \(F_v^\times/F_v^{\times n}\).

## The fundamental extensions

Let `G` be an affine group scheme over \(F\) with split pinning `p`, `Q` a Weyl-invariant
quadratic form, `𝔈 : LatticeDatum p Q E` a lattice datum and `pK : p.BaseChange F_v` a base
change of the pinning to \(F_v\).

- `functionFieldFundamentalLocalGlobal n hζ ε v 𝔈 pK` is the homomorphism from
  `Fundamental (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v)`, the
  fundamental extension of the base-changed datum formed with the local Hilbert pairing, to
  `FunctionFieldGlobalFundamental k 𝔈 n hζ ε`. It is `LatticeDatum.fundamentalLocalGlobal` with
  the data above.
- `functionFieldFundamentalLocalGlobal_inl`: on the character groups it is
  `latticeQuotientCharacterBaseChange pK Q n`, restriction of characters along the
  identification \(Y_{Q,n}/Y^{sc}_{Q,n}\simeq Y'_{Q_{F_v},n}/Y'^{sc}_{Q_{F_v},n}\).
- `functionFieldFundamentalLocalGlobal_rightHom`: it covers the map
  \(F_v^\times/F_v^{\times n}\to\mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\),
  \(a\mapsto[\text{inclusion of }a\text{ at }v]\).

## The L-group extensions

Take a group \(H_v\) with a homomorphism `ζv` from the character group
\(\operatorname{Hom}(Y'_{Q_{F_v},n}/Y'^{sc}_{Q_{F_v},n},\mathbb C^\times)\) into its centre, a
homomorphism `θ : Hv →* DualGroupPoints Q n` with
\(\theta(\zeta_v\psi)=\) `dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ)`
(`hθ`), groups \(W\) and \(W_v\) with homomorphisms
`ρ : W →* CurveIdelesModPrincipalPow k F n` and `ρv : Wv →* UnitsModPow F_v n`, and
`τ : Wv →* W` with \(\rho(\tau w)\) the class of the inclusion at \(v\) of \(\rho_v w\) (`hρ`).

- `functionFieldLGroupLocalGlobal n hζ ε v 𝔈 pK ζv θ hθ ρ ρv τ hρ` is the homomorphism from
  `LGroup (𝔈.baseChange pK) n (curvePlaceComplexHilbertPairing k F n hζ ε v) ζv ρv`, the L-group
  extension of the base-changed datum over \(W_v\) with kernel \(H_v\), to
  `FunctionFieldGlobalLGroup 𝔈 n hζ ε ρ`, whose kernel is the complex dual group
  `DualGroupPoints Q n` with the pushout `dualCentreCharacter Q n`. It is
  `LatticeDatum.lGroupLocalGlobal` with the data above.
- `functionFieldLGroupLocalGlobal_inl`: on the kernels it is \(\theta\).
- `functionFieldLGroupLocalGlobal_rightHom`: it covers \(\tau\).
- `functionFieldLGroupLocalGlobal_kerSplitting`: it carries the canonical splitting of the local
  extension over \(\operatorname{Ker}\rho_v\) to the canonical splitting
  `functionFieldGlobalLGroupKerSplitting` of the global extension over
  \(\operatorname{Ker}\rho\), at the point \(\tau w\), which lies in \(\operatorname{Ker}\rho\)
  by `hρ`.

## Mathematical origin and scope

Gan and Gao, §13.2 (printed p. 245, PDF p. 263), draw for each place \(v\) of a number field
\(k\) a commutative diagram from the local L-group extension \({}^LG_v\) over \(W_{k_v}\) to
the global one \({}^LG_{\mathbb A}\) over \(W_k\), equal to the identity on the dual group. Their
§13 takes \(k\) to be a number field with \(|\mu_n(k)|=n\) (printed p. 243, PDF p. 261), and the
global fundamental sequence of §13.2 (printed p. 244, PDF p. 262) is built from the global
Hilbert symbol on \(\mathbb A^\times/\mathbb A^{\times n}\) and the image of \(k^\times\). This
module applies the same construction to a function field: its maps are those of
`LocalGlobalLGroup` for the extension \(F_v/F\), and the compatibility of the local and global
Hilbert pairings comes from the definition of the idelic pairing `curveIdeleHilbertPairing` of
`FunctionFieldIdelicHilbert` as the product of the local symbols over all places, so that an
idèle class supported at \(v\) sees only the factor at \(v\).

The module treats the following as inputs and proves nothing about them:

- the homomorphism \(\theta\) between the groups receiving the pushouts, which in the source is
  the identity of the dual group;
- the groups \(W_v\), \(W\), the maps \(\rho_v\), \(\rho\) and the homomorphism \(\tau\), which in
  the source come from the reciprocity maps of local and global class field theory and the
  inclusion \(W_{k_v}\to W_k\).

The local side is the generic `LGroup` of the base-changed datum over an arbitrary group
\(W_v\). The Library's `LocalLGroup` is stated for `F : PadicField p`, a finite extension of
\(\mathbb Q_p\), so it does not apply to \(F_v\), a field of positive characteristic. The module
states no compatibility of local and global reciprocity.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`). §5.1–5.2,
  printed pp. 212–215 (PDF pp. 230–233), on \(Y_{Q,n}\), \(Y_{Q,n}^{sc}\), the extension (5.1)
  and the local fundamental extension. §13.1–13.2, printed pp. 243–245 (PDF pp. 261–263), on the
  adelic cover over a number field, the global L-group extension and the diagram for each place.
