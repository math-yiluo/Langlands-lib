# Local Hilbert symbols of a global function field

Let `k` be a finite field and `F` a function field over `k`. The module uses the
algebra structures `[Algebra k F]`, `[Algebra (RatFunc k) F]`, the compatibility
`[IsScalarTower k (RatFunc k) F]` and `[FunctionField k F]`. Let `n` be positive
(`[NeZero n]`) and let `hζ : (primitiveRoots n F).Nonempty`, so `F` contains a
primitive `n`-th root of unity. For `a b : Fˣ` and every actual place
`v : AlgebraicCurve.Place k F`, the module
`Langlands.KTheory.CurvePlaceHilbertSymbol` defines the local Hilbert symbol of `a`
and `b` at `v`. All of these symbols take values in one group, the global group
`rootsOfUnity n F`. A function field has no archimedean places, so the symbols are
indexed by `AlgebraicCurve.Place k F` alone.

No separability hypothesis on `F` over `RatFunc k` and no hypothesis on the residue
characteristic is assumed.

## The order `n` in the residue fields

- `curvePlaceResidueField_natCast_ne_zero hζ v` says that `(n : v.ResidueField) ≠ 0`.
  A primitive `n`-th root of unity in `F` makes `n` nonzero in `F`
  (`IsPrimitiveRoot.neZero'`). Since `n` in `F` is the image of `n` in `k`, it is
  nonzero in `k`. The valuation ring of `v` contains the image of `k`, so
  `v.ResidueField` is a `k`-algebra, and `n` in `v.ResidueField` is the image of the
  nonzero element `n` of the field `k` under the map `k → v.ResidueField`, which is
  injective because `k` is a field.
- `curvePlaceCompletionResidueField_natCast_ne_zero hζ v` says that
  `(n : 𝓀[curvePlaceCompletion v]) ≠ 0` in the residue field of the valuation
  relation of the completion. It follows from the first statement by the ring
  isomorphism `curvePlaceValuativeResidueEquiv v : v.ResidueField ≃+* 𝓀[curvePlaceCompletion v]`.

These two statements need only the field structures and `[Algebra k F]`. The
construction of the local symbol below does not use them: `hilbertNormResidue` needs
only the primitive root in the completion.

## Transport of roots of unity

The completion embedding `algebraMap F (curvePlaceCompletion v)` is an injective ring
homomorphism, so the completion contains a primitive `n`-th root of unity
(`primitiveRoots_curvePlaceCompletion_nonempty`).
`curvePlaceRootsOfUnityEquiv hζ v` is Mathlib's `rootsOfUnityEquivOfPrimitiveRoots`
for this embedding: the isomorphism
`rootsOfUnity n F ≃* rootsOfUnity n (curvePlaceCompletion v)` given by applying the
embedding (`coe_curvePlaceRootsOfUnityEquiv_apply`). Its inverse is compatible with
the embedding (`algebraMap_curvePlaceRootsOfUnityEquiv_symm_apply`).

## The local symbol

The completion is `curvePlaceCompletion v`, which is Mathlib's
`v.heightOneSpectrum.adicCompletion F`. It carries Mathlib's valuation relation
induced by its adic valuation and its completion topology. The instance
`curvePlaceCompletion_isNonarchimedeanLocalField` of
`Langlands.Global.CurvePlaceCompletionLocalField` makes it a nonarchimedean local
field for these structures, given `[Finite k]` and the function field structures
above. The local Artin map and `hilbertNormResidue` of the Library are taken for this
structure.

`curvePlaceHilbertSymbol hζ v a b` maps `a` and `b` to units of the completion by the
completion embedding. It then evaluates the arithmetic Hilbert norm-residue symbol
`hilbertNormResidue` on these images and applies the inverse of
`curvePlaceRootsOfUnityEquiv hζ v`. The symbol `hilbertNormResidue` evaluates the
Kummer character of the second argument at the arithmetic Artin symbol of the first.

- `curvePlaceRootsOfUnityEquiv_curvePlaceHilbertSymbol` says that
  `curvePlaceRootsOfUnityEquiv hζ v` sends `curvePlaceHilbertSymbol hζ v a b` to the
  Hilbert norm-residue symbol of the images of `a` and `b`, as elements of
  `rootsOfUnity n (curvePlaceCompletion v)`.
- `algebraMap_curvePlaceHilbertSymbol` says the same in the completion: the
  completion embedding sends the value of `curvePlaceHilbertSymbol hζ v a b` in `F` to
  the value of the Hilbert norm-residue symbol of the completed units.
  `curvePlaceHilbertSymbol_eq_iff` says that `curvePlaceHilbertSymbol hζ v a b` is the
  only element of `rootsOfUnity n F` with this image.
- `algebraMap_curvePlaceHilbertSymbol_eq_div` gives the Artin formula. Let `E` be a
  finite abelian extension of the completion, and let `β : E` satisfy `β ^ n = b` in
  `E`. Then the image of the symbol in `E` is `arithmeticFiniteArtin _ E a β / β`,
  where `a` stands for its image in the completion. The proof rewrites by
  `algebraMap_curvePlaceHilbertSymbol` and then applies
  `algebraMap_hilbertNormResidue`.

## Sources and normalization

C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publications
Mathématiques de l'IHÉS 35 (1968), 5–70, §7, printed p. 186 (PDF p. 30). Literature
ID `moore-1968-group-extensions`, SHA-256
`dfd467339cc20e6eb9bd5d3fbdb06ea2fea8efebdeb479ccaaa4a12529a740d4`. Moore treats a
global field `k` of either characteristic. He writes `E_v` for the roots of unity in
the completion `k_v`, `n(v)` for its order, `E` for the roots of unity of the global
field and `n` for their order. He defines the norm residue symbol by
`(a, b)_v = s_v(b)(φ_v(a))`, the Kummer character of `b` at the reciprocity image of
`a`. He sets `b_v(x, y) = f(v)((x, y)_v)`, where `f(v)` is the `m(v)`-th power map
`E_v → E` and `m(v) = n(v)/n`. So all local symbols take values in the global
group `E`.

This module fixes one positive `n` with a primitive `n`-th root of unity in `F`. It
uses the `n`-th symbol at every place, with values in `rootsOfUnity n` of the
completion. The completion embedding identifies that group with
`rootsOfUnity n F`, so the identification with the global group is the inverse of
this isomorphism and needs no power map. When `n` is the order of the full group of
roots of unity in `F`, the two normalizations agree by the power compatibility
`((a, b)_{mn})^m = (a, b)_n` of norm residue symbols. This module does not prove
that compatibility.

John Milnor, *Introduction to Algebraic K-Theory* (1971), §15, Remarks 15.9–15.10,
printed pp. 151–152 (PDF pp. 153–154). Literature ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`. Milnor fixes the
arithmetic convention in which the first argument acts on a radical of the second,
which `hilbertNormResidue` follows.
