# Local extensions of completions at curve places

Let `k`, `K` and `L` be fields in one universe, with `L/K` finite, `k` finite,
`K` a function field over `k` with its given `RatFunc k`-algebra structure, and
compatible `k`-algebra structures on `K` and `L`. For an actual place
`p : AlgebraicCurve.Place k K` and an upper place `q : CurvePlacesAbove k L p`, the
module `Langlands.Global.CurvePlaceLocalExtension` collects three facts about the
completed extension `curvePlaceCompletion q.1 / curvePlaceCompletion p`. The algebra
structure on the completions is the one from
`Langlands.Global.CurvePlaceCompletionExtension`, given by the continuous ring
homomorphism `completionMap p q`.

These are standard local–global facts on completions of a finite extension. The norm
formula is Neukirch, *Algebraic Number Theory* (Springer, 1999), Ch. II, Corollary
(8.4), p. 164, which Neukirch derives from Proposition (8.3) on the same page,
`L ⊗_K K_v ≅ ∏_{w|v} L_w`, for separable `L/K`. For curve places the tensor
decomposition of `Langlands.Global.CurvePlaceCompletedTensorEquiv` needs no separability premise, so the norm formula here has
none either.

## Valuations

`ramificationIdx_ne_zero` proves that the ramification index of `q` over `p` is
nonzero. The equality `localDegree_eq p q` writes the local degree
`finrank (curvePlaceCompletion p) (curvePlaceCompletion q.1)` as the product of the
ramification index and the inertia degree, and the local degree of a nonzero vector
space is positive.

The instance `hasExtension` proves
`Valuation.HasExtension (valuation (curvePlaceCompletion p)) (valuation (curvePlaceCompletion q.1))`
for the intrinsic valuations of the two completions, which are the valuations of the
valuative relations used by their `IsNonarchimedeanLocalField` instances. Both are
equivalent to the completed adic valuations `Valued.v`. The theorem
`valuation_completionMap` says that the adic valuation of `completionMap p q x` is the
`e`-th power of that of `x`, where `e` is the ramification index. Since `e ≠ 0`,
taking `e`-th powers preserves and reflects the order on `ℤᵐ⁰`, so the lower
valuation is the restriction of the upper one up to equivalence.

## Separability

`mem_of_forall_algebraMap_mem` proves that a `curvePlaceCompletion p`-subalgebra of
`curvePlaceCompletion q.1` containing the image of `L` is everything. The theorem
`tensorMap_surjective` of `Langlands.Global.CurvePlaceCompletionExtension` says that
the map `curvePlaceCompletion p ⊗[K] L → curvePlaceCompletion q.1`,
`a ⊗ x ↦ completionMap p q a * x`, is onto: its range is dense and, being a
finite-dimensional subspace over the complete field `curvePlaceCompletion p`, closed.
So every element is the image of some tensor, and `mem_of_forall_algebraMap_mem`
inducts on that tensor: the image `completionMap p q c * x = c • x` of a pure tensor
`c ⊗ x` lies in the subalgebra because `x` does, and images of sums are sums.

`isSeparable` proves that `curvePlaceCompletion q.1` is separable over
`curvePlaceCompletion p` when `L/K` is separable. Each element of `L` is separable
over `K`, so its image in the upper completion is separable over `K` and hence over
the lower completion. The separable closure of the lower completion in the upper one
is therefore a subalgebra containing the image of `L`, hence everything, and
`separableClosure.eq_top_iff` gives separability.

## Norms

`algebraMap_norm_eq_prod` proves, for `a : L`,

`algebraMap K (curvePlaceCompletion p) (Algebra.norm K a) = ∏ q, Algebra.norm (curvePlaceCompletion p) (algebraMap L (curvePlaceCompletion q.1) a)`,

the product over all `q : CurvePlacesAbove k L p`. The theorem
`AdelicFunctoriality.norm_baseChange` says that the norm of `1 ⊗ a` in the base change
`curvePlaceCompletion p ⊗[K] L` is the image of the global norm. The algebra
isomorphism `allTensorEquiv p` takes this base change onto the product of all upper
completions, sending `1 ⊗ a` to the family of images of `a`
(`allTensorEquiv_one_tmul`); norms are invariant under algebra isomorphisms, and
`AdelicFunctoriality.norm_pi` says that the norm on a finite product algebra
is the product of the norms of the components. No separability premise is needed.
