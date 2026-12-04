# The Hilbert pairing of function-field idèles

Let \(F\) be a function field over a finite field \(k\). `CurveIdeleGroup k F` is the unit
group of `CurvePlaceAdeleRing k F`. That ring is the restricted product of the completions
\(F_v\) = `curvePlaceCompletion v` over all places `v : AlgebraicCurve.Place k F`, relative to
their valuation rings `curvePlaceCompletionIntegers v`. Suppose \(F\) contains a primitive
\(n\)-th root of unity with \(n>0\) (`[NeZero n]`, `hζ : (primitiveRoots n F).Nonempty`). Then
`curveIdeleHilbertPairing` is the product over all places of the arithmetic Hilbert symbols of
degree \(n\). Each factor is `curvePlaceSteinbergSymbol hζ v` evaluated on the components of the
two idèles, with its value already transported to `rootsOfUnity n F`. The module is the
function-field counterpart of `Langlands.KTheory.NumberFieldIdelicHilbert`. The ring of adèles
and the local symbols use the same completions `curvePlaceCompletion v`, so the component maps
need no comparison between models of the completions. A function field has only
nonarchimedean places, so no place needs a separate treatment as an infinite place.

## Idèles and their components

`curveIdeleComponent v` is the component at \(v\) of an idèle, as a unit of \(F_v\).
`curveSinglePlaceIdele v` inserts \(x\in F_v^\times\) at \(v\) and uses one at every other place.
It composes `RestrictedProduct.mulSingleMonoidHom`, on the restricted product of the unit
groups relative to the integral unit subgroups, with the inverse of
`RestrictedProduct.unitsEquiv`. `curveIdeleComponent_curveSinglePlaceIdele_same` and
`curveIdeleComponent_curveSinglePlaceIdele_of_ne` evaluate its components.
`curvePrincipalIdele k F` maps \(F^\times\) to the idèles through the diagonal ring homomorphism
`curvePlaceAdeleDiagonal k F`, and `curveIdeleComponent_curvePrincipalIdele` shows that the
component at \(v\) of a principal idèle is the image of the defining unit in \(F_v\).

`eventually_curveIdeleComponent_mem_curvePlaceUnits` shows that the components of an idèle
lie in `curvePlaceUnits v` at almost all places, that is outside a finite set. The restricted
product condition, applied to the idèle and to its inverse, makes both components integral at
almost all places. An element of \(F_v^\times\) and its inverse both of valuation at most one
have valuation exactly one, and `mem_curvePlaceUnits_iff` identifies such elements with
`curvePlaceUnits v`.

## Power classes

For every natural number \(n\), `CurveIdelesModPow k F n` is the quotient of the idèle group by
its \(n\)-th powers. Homomorphisms preserve \(n\)-th powers, so insertion, components and the
principal map induce `curveSinglePlaceIdeleModPow v`, `curveIdeleComponentModPow v` and
`curvePrincipalIdeleModPow k F n` on classes modulo \(n\)-th powers, with `UnitsModPow` from
`Langlands.GaloisCohomology.Field.KummerSequence` for the local and global unit groups.
`curvePrincipalPlaceModPow v` is the composite map \(F^\times/F^{\times n}\to
F_v^\times/F_v^{\times n}\), and `curvePrincipalPlaceModPow_mk` evaluates it on a unit of
\(F\). `curveIdeleComponentModPow_singlePlace` shows that the component at \(v\) of a class
inserted at \(v\) is the class itself.

`CurveIdelesModPrincipalPow k F n` is the quotient of `CurveIdelesModPow k F n` by the image
of `curvePrincipalIdeleModPow k F n`, that is
\(\mathbb A_F^\times/(F^\times\mathbb A_F^{\times n})\). `CurveIdeleClassGroup k F` is the idèle
class group \(C_F=\mathbb A_F^\times/F^\times\). `curveIdeleClassModPowEquiv` identifies
\(C_F/C_F^n\) with `CurveIdelesModPrincipalPow k F n`. Let \(P\) be the principal subgroup
and \(H\) the subgroup of \(n\)-th powers. The image of \(P\vee H\) in
\(\mathbb A_F^\times/P\) is the power subgroup, because the quotient map is surjective and
preserves powers. Its image in \(\mathbb A_F^\times/H\) is the principal image. Lean applies
`QuotientGroup.quotientQuotientEquivQuotient` to both images and composes the first
equivalence with the inverse of the second. `curveIdeleClassModPowEquiv_mk` gives the
resulting equality on representative idèles. The power quotients, the homomorphisms on their
classes and the equivalence hold for every natural number \(n\), including zero, and need no
root of unity.

## The pairing

`curvePlaceHilbertPairing hζ v` is `curvePlaceSteinbergSymbol hζ v` as a bimultiplicative map
on \(F_v^\times\). `curveIdeleHilbertFactor hζ a b v` is its value on the components of the
idèles \(a\) and \(b\) at \(v\). `curveIdeleHilbertFactor_hasFiniteMulSupport` combines the
local-unit condition for both idèles with `curvePlaceSteinbergSymbol_units`, which gives value
one on two local units. Hence only finitely many factors differ from one, and
`curveIdeleHilbertPairing hζ a b` is their finite product (`finprod`). Bimultiplicativity
follows from the local bimultiplicativity and `finprod_mul_distrib`.
`curveIdeleHilbertPairing_swap` shows skew-symmetry: swapping the arguments of each local
Steinberg symbol inverts its value. `curveIdeleHilbertPairing_curvePrincipalIdele` is Hilbert
reciprocity: on two principal idèles the factors are the local symbols of the images of the
defining units, and `finprod_curvePlaceSteinbergSymbol` shows that their product is one.
`curveIdeleHilbertPairing_curveSinglePlaceIdele` evaluates the pairing of an idèle against an
element inserted at \(v\). By `finprod_eq_single` only the factor at \(v\) contributes, since
the inserted idèle has component one elsewhere and the local symbol is one when its second
argument is one.

The local and idelic pairings descend in both variables to
`curvePlaceHilbertPairingModPow hζ v` and `curveIdeleHilbertPairingModPow hζ`. Multiplicativity
and the exponent \(n\) of \(\mu_n(F)\) imply that an \(n\)-th power in either input pairs
trivially with every element in the other. The descended idelic pairing is skew-symmetric
(`curveIdeleHilbertPairingModPow_swap`), and `curveIdeleHilbertPairingModPow_trivial` shows that
it is trivial on pairs of classes in the image of `curvePrincipalIdeleModPow k F n`. Pairing an
idèle power class against a class \(x\) inserted at \(v\) gives the local pairing of its
component at \(v\) with \(x\) (`curveIdeleHilbertPairingModPow_singlePlace`). In particular two
classes inserted at the same place have their local pairing
(`curveIdeleHilbertPairingModPow_singlePlace_singlePlace`). For a principal first input
\(b\in F^\times/F^{\times n}\), the component class is the image of \(b\) under
`curvePrincipalPlaceModPow v` (`curveIdeleHilbertPairingModPow_principal_singlePlace`).

## Sources

- Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §13.2, printed pp. 244–245 (PDF pp. 262–263). Registered
  source `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`. Section 13 takes the
  global field to be a number field. Section 13.2 uses the global Hilbert symbol on
  \(\mathbb A^\times/\mathbb A^{\times n}\) to define the first-twist cocycle, and its triviality
  on the image of the global units gives the splitting that descends the extension to
  \(\mathbb A^\times/(k^\times\mathbb A^{\times n})\). This module supplies the same objects for
  a function field over a finite field.
- Jean-Luc Brylinski and Pierre Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), §10.4, (10.4.1)–(10.4.2), printed p. 70. Registered
  source `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`. There \(F\) is any
  global field, function fields included. The reciprocity law stated there says that for
  \(x,y\in F^\times\) the family of local Hilbert symbols \((x,y)_v\in\mu_v\) lies in the kernel
  of the map (10.4.1) to the roots of unity of \(F\), which raises each \((x,y)_v\) to the index
  \([\mu_v:\mu]\). The symbols of this module have degree \(n\) and values transported to
  \(\mu_n(F)\), and their reciprocity is a product formula.

The construction derives the pairing and its local restrictions from the degree-\(n\) symbols
and reciprocity of `Langlands.KTheory.FunctionFieldHilbertSteinberg`. The identification of the
base quotient follows from the group calculation above.
