# The global L-group of a Brylinski–Deligne cover over a function field

Let \(F\) be a function field over a finite field \(k\) and \(n>0\) with
`hζ : (primitiveRoots n F).Nonempty`, so that \(\mu_n(F)\) has \(n\) elements. Fix a
homomorphism `ε : rootsOfUnity n F →* ℂˣ`. This module specializes
[the global fundamental extension and L-group extension of a lattice datum](GlobalFundamentalExtension.md)
to the idelic data of a function field. The base group \(A\) is
\(\mathbb A_F^\times/\mathbb A_F^{\times n}\) (`CurveIdelesModPow k F n`). The pairing is the
idelic Hilbert pairing of `Langlands.KTheory.FunctionFieldIdelicHilbert` followed by `ε`. The
subgroup \(R\) is the image of \(F^\times/F^{\times n}\), and the quotient \(A/R\) is
\(\mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\) (`CurveIdelesModPrincipalPow k F n`). The
kernel is mapped into the centre of the complex dual group
(`Langlands.Covering.BrylinskiDeligne.DualGroup`).

Gan–Gao §13 treats number fields: its first paragraph, on printed p. 243, takes the global
field \(k\) to be a number field with ring of adèles \(\mathbb A\). This module applies the
same construction, that of §13.2, to a function field. The construction of the module
`GlobalFundamentalExtension` is stated over any field and takes the global input as arguments:
the group \(A\), a pairing on it with \(n\)-torsion values that is skew and trivial on a
subgroup \(R\), and a map \(j\) from \(F^\times/F^{\times n}\) into \(R\). For a function
field `Langlands.KTheory.FunctionFieldIdelicHilbert` supplies the idèles modulo \(n\)-th powers,
the idelic Hilbert pairing with its reciprocity law and the principal map. The module
parallels `Langlands.Covering.BrylinskiDeligne.NumberFieldGlobalLGroup`, which carries out the
construction for a number field.

## The Hilbert pairing with complex values

- `curveIdeleComplexHilbertPairing k F n hζ ε` is the bimultiplicative pairing
  \((a,b)\mapsto\varepsilon((a,b)_n)\) on \(\mathbb A_F^\times/\mathbb A_F^{\times n}\), where
  \((a,b)_n\) is `curveIdeleHilbertPairingModPow hζ a b`, the product over all places of the
  arithmetic local Hilbert symbols of the components. `curveIdeleComplexHilbertPairing_apply`
  and `curveIdeleComplexHilbertPairing_mk` give its values on classes and on idèles.
- `curveIdeleComplexHilbertPairing_pow`: its values are \(n\)-torsion, because
  \((a,b)_n\in\mu_n(F)\).
- `curveIdeleComplexHilbertPairing_swap`: swapping the arguments inverts the value
  (`curveIdeleHilbertPairingModPow_swap`).
- `curveIdeleComplexHilbertPairing_principal`: the pairing is trivial on pairs of classes in the
  image of `curvePrincipalIdeleModPow k F n`, the map
  \(F^\times/F^{\times n}\to\mathbb A_F^\times/\mathbb A_F^{\times n}\) induced by the diagonal
  embedding. This is Hilbert reciprocity in the form `curveIdeleHilbertPairingModPow_trivial`.
- `curvePrincipalIdeleModPow_mem_range` records that the principal map lands in its range, the
  inclusion datum `hj` of the global construction.
- `curvePlaceComplexHilbertPairing k F n hζ ε v` is the local pairing
  \((x,y)\mapsto\varepsilon((x,y)_{n,v})\) on \(F_v^\times/F_v^{\times n}\) at a place \(v\)
  (`curvePlaceHilbertPairingModPow`). `curveIdeleComplexHilbertPairing_comp_singlePlace` states
  that the idelic pairing, restricted in both arguments along `curveSinglePlaceIdeleModPow v`,
  which inserts a class at \(v\) and \(1\) elsewhere, is this local pairing
  (`curveIdeleHilbertPairingModPow_singlePlace_singlePlace`).

## From the idèle class group to \(\mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\)

- `curveIdeleClassPowerClass k F n` maps the idèle class group
  `CurveIdeleClassGroup k F` \(=\mathbb A_F^\times/F^\times\) onto
  `CurveIdelesModPrincipalPow k F n`. It is the quotient map by \(n\)-th powers followed by
  `curveIdeleClassModPowEquiv`, which identifies \(C_F/C_F^n\) with
  \(\mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\).
  `curveIdeleClassPowerClass_surjective` holds because both factors are onto, and
  `curveIdeleClassPowerClass_mk` evaluates the map on the class of an idèle.

## The global fundamental extension

For an affine group scheme `G` over \(F\) with split pinning `p`, a Weyl-invariant quadratic
form `Q` and a lattice datum `𝔈 : LatticeDatum p Q E`:

- `FunctionFieldGlobalFundamental k 𝔈 n hζ ε` and
  `functionFieldGlobalFundamentalExtension k 𝔈 n hζ ε` are the group and the extension

  \[
  1\to\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\to E_1+E_2\to
  \mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\to 1
  \]

  given by `GlobalFundamental` and `globalFundamentalExtension` with
  \(A=\mathbb A_F^\times/\mathbb A_F^{\times n}\), \(h=\)
  `curveIdeleComplexHilbertPairing k F n hζ ε`, \(R\) the range of
  `curvePrincipalIdeleModPow k F n` and \(j=\) `curvePrincipalIdeleModPow k F n`.
  \(E_1\) is the extension with cocycle \(c_1(a,b)(y)=\varepsilon((a,b)_n)^{Q(y)}\), divided by
  the image of \(F^\times\) under its splitting there. \(E_2\) is the character dual of the
  lattice extension (5.1) of \(Y_{Q,n}/Y^{sc}_{Q,n}\) by \(F^\times/F^{\times n}\), pulled back
  along \([a]\mapsto\bigl(b\mapsto\varepsilon((j(b),a)_n)\bigr)\) for
  \(b\in F^\times/F^{\times n}\). This map
  \(\mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\to\operatorname{Hom}(F^\times/F^{\times n},
  \mathbb C^\times)\) is well defined by Hilbert reciprocity. The extension is the Baer sum of
  \(E_1\) and \(E_2\), as in Gan–Gao §13.2.
- `functionFieldGlobalFundamentalExtension_central`: the kernel is central.

## The global L-group extension

The L-group section takes a group \(W\) and a homomorphism
`ρ : W →* CurveIdelesModPrincipalPow k F n`. In Gan–Gao §13.2, for a number field, \(W\) is
the global Weil group and \(\rho\) is its map to the idèle class group followed by the
projection to \(\mathbb A^\times/k^\times\mathbb A^{\times n}\).

- `FunctionFieldGlobalLGroup 𝔈 n hζ ε ρ` and `functionFieldGlobalLGroupExtension 𝔈 n hζ ε ρ`
  are the group and the extension

  \[
  1\to\overline G^\vee(\mathbb C)\to {}^L\overline G\to W\to 1
  \]

  with kernel `DualGroupPoints Q n`. They are given by `GlobalLGroup` and
  `globalLGroupExtension` with \(\zeta=\) `dualCentreCharacter Q n`: the global fundamental
  extension is pushed out into the centre of the dual group and pulled back along \(\rho\).
- `functionFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ` is the canonical splitting over the kernel
  of \(\rho\), and `functionFieldGlobalLGroupExtension_rightHom_kerSplitting` says that it is a
  section there. This is the function-field form of the splitting over
  \(W_{k,n}=\ker(W_k\to k^\times\backslash\mathbb A^\times/\mathbb A^{\times n})\) in Gan–Gao
  §13.3.
- For a group \(W\) with a homomorphism `σ : W →* CurveIdeleClassGroup k F`,
  `FunctionFieldIdeleClassGlobalLGroup k 𝔈 n hζ ε σ` and
  `functionFieldIdeleClassGlobalLGroupExtension k 𝔈 n hζ ε σ` are the case
  \(\rho=\) `curveIdeleClassPowerClass k F n` \(\circ\,\sigma\).

The construction takes any homomorphism `ε`, including an embedding of \(\mu_n(F)\) into
\(\mathbb C^\times\). In the global section \(k\) and \(F\) lie in `Type`, because the pinned
dual group places the base field and \(\mathbb C\) in the same universe. The pairing and the map
from the idèle class group are universe-polymorphic.

## Scope

This module does not contain the global Weil group of a function field or a map from it to the
idèle class group; the L-group is formed over any group with a homomorphism to
\(\mathbb A_F^\times/F^\times\mathbb A_F^{\times n}\) or to \(C_F\). It also does not contain
the commutative diagram of Gan–Gao §13.2 that compares the local L-groups with the global one.

## Implementation note

The module declares a local instance `curveIdelesModPowCommGroup`, a commutative group
structure on \(\mathbb A_F^\times/\mathbb A_F^{\times n}\) whose underlying group is the
quotient group structure `QuotientGroup.Quotient.group`. `curvePrincipalIdeleModPow` and
`CurveIdelesModPrincipalPow` are formed with that group structure, while the generic
construction needs a `CommGroup`. Mathlib's default commutative quotient structure
`QuotientGroup.Quotient.commGroup` is definitionally equal to it (the two are equal by `rfl`),
so the choice does not change the mathematics. Without the local instance, elaborating
`FunctionFieldGlobalLGroup`, `functionFieldGlobalLGroupExtension` and
`functionFieldGlobalLGroupKerSplitting` reaches the default heartbeat limit in `whnf`. With
the local instance the underlying group of \(\mathbb A_F^\times/\mathbb A_F^{\times n}\) is
reached by a projection of the structure constructor, without unfolding the commutative
quotient structure, as in `NumberFieldGlobalLGroup`. Outside this module the declaration is not
an instance.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), 187–275; in the retained volume the PDF page is the
  printed page plus 18. Section 13 takes the global field to be a number field (printed
  p. 243, PDF p. 261). §13.1, printed p. 243, assumes \(|\mu_n(k)|=n\). §13.2, printed
  pp. 244–245 (PDF pp. 262–263), defines the dual group as in the local case, the global
  fundamental sequence from the global Hilbert symbol on \(\mathbb A^\times/\mathbb A^{\times n}\),
  the quotient \(\mathbb A^\times/k^\times\mathbb A^{\times n}\), the extensions \(E_1\) and
  \(E_2\) and their Baer sum, and the global L-group extension by pullback to the global Weil
  group and pushout to the dual group. §13.3, printed p. 245 (PDF p. 263), gives the canonical
  splitting over \(W_{k,n}\). The source ID is `gan-gao-2018-langlands-weissman-program`,
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`. This module
  applies the same construction to a function field, with the pairing and reciprocity of
  `Langlands.KTheory.FunctionFieldIdelicHilbert`.
- Martin H. Weissman, *L-groups and parameters for covering groups*, Astérisque 398 (2018),
  33–186, in the same retained volume as the source `gan-gao-2018-langlands-weissman-program`
  (same file and SHA-256). The introduction, printed pp. 33–34 (PDF pp. 51–52), considers
  covers of quasisplit groups over a local or global field and defines their L-groups by a
  different construction, with a gerbe giving the second twist.
