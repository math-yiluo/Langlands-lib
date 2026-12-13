# The Hilbert pairing of number-field idèles

For a number field \(K\) containing a primitive \(n\)-th root of unity with \(n>0\),
`ideleHilbertPairing` is the product of the arithmetic Hilbert symbols of its
completions. Each factor is `placeSteinbergSymbol` evaluated on the components
of the two idèles, with its value already transported to `rootsOfUnity n K`.

In `Langlands.ClassFieldTheory.Global.Artin.IdeleComponents`,
at a finite place `idelePlaceComponent` uses
`finitePlaceLocalArtinInputMonoidHom` to carry the adic completion component
to the absolute-value completion used by the Hilbert symbol. The comparison
from the absolute-value completion to the adic completion is isometric.
An integral unit and its inverse each have norm at most one, so the unit
has norm one in both models and belongs to
`finitePlaceUnits` by `localArtinInput_mem_finitePlaceUnits`.
The restricted product condition gives an integral unit
at almost all finite places, and `placeUnits` contains every element at the
infinite places. Combining this condition for both idèles with
`eventually_placeSteinbergSymbol_units` gives finite multiplicative support.
Bimultiplicativity follows from the local bimultiplicativity and
`finprod_mul_distrib`. Swapping the arguments in each local Steinberg symbol
inverts its value. On principal idèles the components are the images of the
defining elements of \(K^\times\) under the completion embeddings.
Hilbert reciprocity in `finprod_placeSteinbergSymbol` therefore gives value one
on pairs of principal idèles.

The local and idelic pairings descend in both variables to
`placeHilbertPairingModPow` and `ideleHilbertPairingModPow`. Multiplicativity
and the exponent of \(\mu_n(K)\) imply that an \(n\)-th power in either
input pairs trivially with every element in the other input. The descended
idelic pairing is skew-symmetric, and `ideleHilbertPairingModPow_trivial`
gives triviality on pairs in the image of `principalIdeleModPow`, the diagonal
map on power classes.

`singlePlaceIdele` inserts an element of \(K_v^\times\) at \(v\) and uses one
at every other place. At a finite place it uses the forward comparison
`finitePlaceCompletionUnitsContinuousMulEquiv`. Insertion and component
projection induce `singlePlaceIdeleModPow` and `idelePlaceComponentModPow`
on power classes, since homomorphisms preserve \(n\)-th powers. Pairing an
idèle power class against \(x\) inserted at \(v\) gives the symbol of its
component at \(v\) and \(x\) in \(K_v^\times/K_v^{\times n}\). The identity
`finprod_eq_single` reduces the product to its \(v\)-factor. This gives the
local symbol on two classes inserted at the same place. For a principal
first input \(b\in K^\times/K^{\times n}\), the component class \(b_v\) is
the image of \(b\) under `principalPlaceModPow v`.

`ideleClassModPowEquiv` identifies \(C_K/C_K^n\), with
\(C_K=\mathbb A_K^\times/K^\times\), with `IdelesModPrincipalPow K n`, the
quotient of idèles modulo powers by the principal image. This is the
identification of both groups with
\(\mathbb A_K^\times/(K^\times\mathbb A_K^{\times n})\). Let \(P\) be the
principal subgroup and \(H\) the subgroup of \(n\)-th powers. The image of
\(P\vee H\) in \(\mathbb A_K^\times/P\) is the power subgroup because
the quotient map is surjective and preserves powers. Its image in
\(\mathbb A_K^\times/H\) is the principal image. Lean applies
`QuotientGroup.quotientQuotientEquivQuotient` to both images and composes
the first equivalence with the inverse of the second.
`ideleClassModPowEquiv_mk` gives the resulting equality on representative
idèles. The power quotients, homomorphisms on their classes, and equivalence
hold for every natural number \(n\), including zero.

## Source

Wee Teck Gan and Fan Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), §13.2, printed pp. 244–245 (PDF pp. 262–263).
Registered source `gan-gao-2018-langlands-weissman-program`, SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
Section 13.2 uses the global symbol on idèle power classes to define the
first-twist cocycle. Triviality on the principal image supplies the
splitting used to descend the extension to
\(\mathbb A_K^\times/(K^\times\mathbb A_K^{\times n})\). The construction here
derives the pairing and its local restrictions from the fixed-degree symbols
and reciprocity of `Langlands.KTheory.NumberFieldHilbertSteinberg`. The
identification of the base quotient follows from the group calculation above.
