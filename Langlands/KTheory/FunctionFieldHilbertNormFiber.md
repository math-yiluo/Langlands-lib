# Hilbert symbols over the places above a curve place

Let `k`, `K` and `L` be fields in one universe, with `k` finite, `K` and `L`
function fields over `k` with their given `RatFunc k`-algebra structures, `L/K`
finite and separable, and compatible `k`-algebra structures. Fix `n ≠ 0` with a
primitive `n`-th root of unity in `K` and in `L`. The module
`Langlands.KTheory.FunctionFieldHilbertNormFiber` proves that for a place `p` of `K`,
a unit `a` of `L` and a unit `b` of `K`,

`∏_{q | p} (a, b)_q = (N_{L/K} a, b)_p`

in `μ_n(L)`, the right side carried from `μ_n(K)` by `restrictRootsOfUnity`. Here
`(·,·)_v` is `curvePlaceHilbertSymbol` at the place `v`, the arithmetic Hilbert
symbol of the completion read back in the global roots of unity, and the product
runs over all `q : CurvePlacesAbove k L p`.

This is the global form of the norm compatibility of the Hilbert symbol, Serre,
*Local Fields* (Springer GTM 67, 1979), Ch. XIV, §2, Exercise 4, p. 209, combined
with the decomposition of the global norm into local norms, Neukirch, *Algebraic
Number Theory* (Springer, 1999), Ch. II, Corollary (8.4), p. 164.

## First-entry homomorphism

`hilbertNormResidueLeft hζ b` is `a ↦ hilbertNormResidue hζ a b` as a monoid
homomorphism `Fˣ →* rootsOfUnity n F` for a nonarchimedean local field `F`. The
symbol is defined by applying the Kummer pairing to the arithmetic Artin image of
`a`, and both steps are homomorphisms in `a`.

## One upper place

`curvePlaceHilbertSymbol_above` proves, for `q : CurvePlacesAbove k L p`, that
`(a, b)_q` is the image of the local symbol at `p` of
`N_{L_q/K_p}(a)` and `b`, read back in `μ_n(K)` and carried to `μ_n(L)`. The proof
embeds both sides into the completion `L_q`, where
`algebraMap_curvePlaceHilbertSymbol` identifies the global symbol with the
local one. The image of `b` in `L_q` is the image of its image in `K_p` under the
completed extension map (`completionMap_algebraMap`). The local norm compatibility
`hilbertNormResidueNorm`, applied to the separable extension `L_q/K_p` with the
valuation extension `CurvePlaceLocalExtension.hasExtension` and separability
`CurvePlaceLocalExtension.isSeparable`, gives
`(a, b)_{L_q} = (N_{L_q/K_p} a, b)_{K_p}` in `L_q`. The remaining rewrites are the
scalar towers `K → L → L_q` and `K → K_p → L_q`.

## The fiber product

`prod_curvePlaceHilbertSymbol_above` proves the displayed formula. Applying the
previous theorem at each `q` and using that `restrictRootsOfUnity`, the inverse of
`rootsOfUnityEquivOfPrimitiveRoots` and `hilbertNormResidueLeft` are
homomorphisms, the product becomes the symbol at `p` of
`∏_q N_{L_q/K_p}(a)`. By `CurvePlaceLocalExtension.algebraMap_norm_eq_prod` this
product is the image in `K_p` of the global norm `N_{L/K}(a)`, which is the
argument of `curvePlaceHilbertSymbol hζ p (normUnits K L a) b`.
