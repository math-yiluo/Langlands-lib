# The global L-group of a Brylinski–Deligne cover over a number field

Let \(K\) be a number field and \(n>0\) with `hζ : (primitiveRoots n K).Nonempty`, so that
\(\mu_n(K)\) has \(n\) elements, as Gan–Gao assume in §13.1. Fix a homomorphism
`ε : rootsOfUnity n K →* ℂˣ`. This module specializes
[the global fundamental extension and L-group extension of a lattice datum](GlobalFundamentalExtension.md)
to the data of Gan–Gao §13.2. The base group \(A\) is
\(\mathbb A_K^\times/\mathbb A_K^{\times n}\) (`IdelesModPow K n`). The pairing is the idelic
Hilbert pairing of `Langlands.KTheory.NumberFieldIdelicHilbert` followed by `ε`. The subgroup
\(R\) is the image of \(K^\times/K^{\times n}\), and the quotient \(A/R\) is
\(\mathbb A_K^\times/K^\times\mathbb A_K^{\times n}\) (`IdelesModPrincipalPow K n`). The kernel
is mapped into the centre of the complex dual group
(`Langlands.Covering.BrylinskiDeligne.DualGroup`).

## The Hilbert pairing with complex values

- `ideleComplexHilbertPairing K n hζ ε` is the bimultiplicative pairing
  \((a,b)\mapsto\varepsilon((a,b)_n)\) on \(\mathbb A_K^\times/\mathbb A_K^{\times n}\), where
  \((a,b)_n\) is `ideleHilbertPairingModPow hζ a b`, the product over all places of the
  arithmetic local Hilbert symbols of the components. `ideleComplexHilbertPairing_apply` and
  `ideleComplexHilbertPairing_mk` give its values on classes and on idèles.
- `ideleComplexHilbertPairing_pow`: its values are \(n\)-torsion, because
  \((a,b)_n\in\mu_n(K)\).
- `ideleComplexHilbertPairing_swap`: swapping the arguments inverts the value
  (`ideleHilbertPairingModPow_swap`).
- `ideleComplexHilbertPairing_principal`: the pairing is trivial on pairs of classes in the
  image of `principalIdeleModPow`, the map \(K^\times/K^{\times n}\to\mathbb A_K^\times/\mathbb
  A_K^{\times n}\) induced by the diagonal embedding. This is Hilbert reciprocity in the form
  `ideleHilbertPairingModPow_trivial`.
- `principalIdeleModPow_mem_range` records that the principal map lands in its range, the
  inclusion datum `hj` of the global construction.
- `placeComplexHilbertPairing K n hζ ε v` is the local pairing
  \((x,y)\mapsto\varepsilon((x,y)_{n,v})\) on \(K_v^\times/K_v^{\times n}\) at a place \(v\)
  (`placeHilbertPairingModPow`).
  `ideleComplexHilbertPairing_comp_singlePlace` states that the idelic pairing restricted
  along `singlePlaceIdeleModPow v`, which inserts a class at \(v\) and \(1\) elsewhere, in
  both arguments is this local pairing
  (`ideleHilbertPairingModPow_singlePlace_singlePlace`).

## From the idèle class group to \(\mathbb A_K^\times/K^\times\mathbb A_K^{\times n}\)

- `ideleClassPowerClass K n` maps Mathlib's idèle class group
  `NumberField.IdeleClassGroup (𝓞 K) K` onto `IdelesModPrincipalPow K n`. It is the composite
  of the inverse of `Langlands.ClassFieldTheory.Global.Artin.nyllIdeleClassEquiv K`, which compares the idèle class
  group used by `NumberFieldIdelicHilbert` with Mathlib's, the quotient map by \(n\)-th
  powers, and `ideleClassModPowEquiv`, which identifies \(C_K/C_K^n\) with
  \(\mathbb A_K^\times/K^\times\mathbb A_K^{\times n}\).
  `ideleClassPowerClass_surjective` holds because each factor is onto.
- For a class family `c`, a finite Galois extension \(L/K\) of number fields and the relative
  Weil group `RelativeWeilGroup c K L`, `relativeWeilPowerClass K n c L` is
  \(w\mapsto\) `ideleClassPowerClass K n (RelativeWeilGroup.transfer c K L w)`\(^{-1}\)
  (`relativeWeilPowerClass_apply`).

The inverse is taken on purpose. The Frobenius section of
[the relative Weil transfer](../../ClassFieldTheory/Global/RelativeWeilTransfer.md), which is
documentation and not a Lean statement, explains the normalization when `c K L` is the
arithmetic fundamental class of Artin–Tate. There `transfer c K L` sends an arithmetic
Frobenius element to the class of a uniformizer, and its inverse is Tate's \(\tau_K\), which
Tate (1.4.1) normalizes so that uniformizers correspond to geometric Frobenius elements.
[The local L-group](LocalLGroup.md) maps \(W_F\) to \(F^\times/F^{\times n}\) by
`weilPowerClass`, which is geometrically normalized in the same way. This module does not
prove compatibility of `relativeWeilPowerClass` with the local maps.

## The global fundamental extension

For an affine group scheme `G` over \(K\) with split pinning `p`, a Weyl-invariant quadratic
form `Q` and a lattice datum `𝔈 : LatticeDatum p Q E`:

- `NumberFieldGlobalFundamental 𝔈 n hζ ε` and `numberFieldGlobalFundamentalExtension 𝔈 n hζ ε`
  are the group and the extension

  \[
  1\to\operatorname{Hom}(Y_{Q,n}/Y^{sc}_{Q,n},\mathbb C^\times)\to E_1+E_2\to
  \mathbb A_K^\times/K^\times\mathbb A_K^{\times n}\to 1
  \]

  given by `GlobalFundamental` and `globalFundamentalExtension` with
  \(A=\mathbb A_K^\times/\mathbb A_K^{\times n}\), \(h=\)
  `ideleComplexHilbertPairing K n hζ ε`, \(R\) the range of `principalIdeleModPow` and
  \(j=\) `principalIdeleModPow`.
  \(E_1\) is the extension with cocycle \(c_1(a,b)(y)=\varepsilon((a,b)_n)^{Q(y)}\), divided by
  the image of \(K^\times\) under its splitting there. \(E_2\) is the character dual of the
  lattice extension (5.1) of \(Y_{Q,n}/Y^{sc}_{Q,n}\) by \(K^\times/K^{\times n}\), pulled back
  along \([a]\mapsto\bigl(b\mapsto\varepsilon((j(b),a)_n)\bigr)\) for
  \(b\in K^\times/K^{\times n}\), with \(j=\) `principalIdeleModPow`. This is Gan–Gao's map
  \(\mathbb A_K^\times/K^\times\mathbb A_K^{\times n}\to\operatorname{Hom}(K^\times/K^{\times n},
  \mathbb C^\times)\), well defined by Hilbert reciprocity. These are the two extensions and the
  Baer sum of Gan–Gao §13.2.
- `numberFieldGlobalFundamentalExtension_central`: the kernel is central.

## The global L-group extension

The L-group section takes a group \(W\) and a homomorphism
`ρ : W →* IdelesModPrincipalPow K n`. In the source \(W=W_K\) is the global Weil group and
\(\rho\) is its map to \(C_K\) followed by `ideleClassPowerClass K n`.

- `NumberFieldGlobalLGroup 𝔈 n hζ ε ρ` and `numberFieldGlobalLGroupExtension 𝔈 n hζ ε ρ` are the
  group and the extension

  \[
  1\to\overline G^\vee(\mathbb C)\to {}^L\overline G\to W\to 1
  \]

  with kernel `DualGroupPoints Q n`. They are given by `GlobalLGroup` and
  `globalLGroupExtension` with \(\zeta=\) `dualCentreCharacter Q n`: the global fundamental
  extension is pushed out into the centre of the dual group and pulled back along \(\rho\).
- `numberFieldGlobalLGroupKerSplitting 𝔈 n hζ ε ρ` is the canonical splitting over the kernel
  of \(\rho\), and `numberFieldGlobalLGroupExtension_rightHom_kerSplitting` says that it is a
  section there. For \(W=W_K\) this is the splitting over
  \(W_{K,n}=\ker(W_K\to K^\times\backslash\mathbb A_K^\times/\mathbb A_K^{\times n})\) of
  Gan–Gao §13.3.
- `RelativeWeilGlobalLGroup 𝔈 n hζ ε c L` and `relativeWeilGlobalLGroupExtension 𝔈 n hζ ε c L`
  are the case \(W=W_{L/K}\) with \(\rho=\) `relativeWeilPowerClass K n c L`.

The construction takes any homomorphism `ε`, including the embedding of \(\mu_n(K)\) into
\(\mathbb C^\times\) used by Gan–Gao. In the global section \(K\) lies in `Type`, because the
pinned dual group places the base field and \(\mathbb C\) in the same universe. The pairing,
the map from the idèle class group and `relativeWeilPowerClass` are universe-polymorphic.

## Scope

This module does not contain the absolute global Weil group or the commutative diagram of
Gan–Gao §13.2 that compares the local L-groups \({}^L\overline G_v\) with the global one. That
diagram needs the lattice datum base-changed from \(K\) to \(K_v\) and the compatibility of
the global and local reciprocity maps.

## Implementation note

The module declares a local instance `idelesModPowCommGroup`, a commutative group structure on
\(\mathbb A_K^\times/\mathbb A_K^{\times n}\) whose underlying group is the quotient group
structure `QuotientGroup.Quotient.group`. `principalIdeleModPow` and `IdelesModPrincipalPow`
are formed with that group structure, while the generic construction needs a `CommGroup`.
Mathlib's default commutative quotient structure is definitionally equal to it, but checking
this inside the quotient by the principal image makes Lean unfold the subgroup of \(n\)-th
powers and time out. With the local instance the underlying group is reached by a projection
of the structure constructor. Since the two structures are definitionally equal, the choice
does not change the mathematics; outside this module the declaration is not an instance.

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018). §13.1, printed p. 243, assumes \(|\mu_n(k)|=n\).
  §13.2, printed pp. 244–245, defines the global fundamental sequence from the global
  Hilbert symbol on \(\mathbb A^\times/\mathbb A^{\times n}\), the quotient
  \(\mathbb A^\times/k^\times\mathbb A^{\times n}\), the extensions \(E_1\) and \(E_2\) and
  their Baer sum, and the global L-group extension by pullback to \(W_k\) and pushout to the
  dual group. §13.3, printed p. 245, gives the canonical splitting over \(W_{k,n}\). The
  source ID is `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979),
  3–26, source `tate-1979-number-theoretic-background`. (1.4.1), printed p. 6: the
  reciprocity map sends uniformizers to inverse (geometric) Frobenius elements.
