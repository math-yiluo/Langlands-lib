# Traces on the irreducible summands of the Harris quotient

This module works on the rational quotient of the product of the real norm-one group `G₁`
and the finite adelic points `G(𝔸_f)`, with the right regular action `π` on `L²` and a
`QuotientSpectrum` `S`. Such an `S` writes `L²` as a Hilbert sum of nonzero closed
invariant subspaces (summands), each irreducible for the full action and occurring with
finite multiplicity. Real translations are
`α a = π (a, 1)`, written `quotientRealAction`, and finite translations are `π (1, g)`.
On one summand `P`, the module factors the trace of the compressed compact quotient test.
The result is the trace of a real test on an irreducible real constituent times the trace
of the finite test on the multiplicity space of that constituent. This is the
factorization `tr π(f) = tr π_∞(f_∞) · tr π_f(f_f)` behind the spectral side
`∑ m(π) tr π(f)` in Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (Invent. Math. 108, 1992), §4, equation (4.1), printed pp. 660–661.

## Results

* `inner_quotientRealAction`: real translations preserve inner products, since right
  translation is an isometry of `L²`.
* `quotientRightRegular_real_finite_comm`: real and finite translations commute, because
  `(1, g)` and `(a, 1)` commute in the product group.
* `summand_irreducible_real_finite`: a summand has no closed subspace other than `0` and
  itself that is invariant under both the real and the finite translations. This follows
  from irreducibility under the full action, since `π (a, g) = α a ∘ π (1, g)`.
* `traceCompression_eq_zero_of_inf_levelFixed_eq_bot`: take a compact open subgroup `J` of
  `G(𝔸_f)` and the compact quotient test `compactQuotientTest` built from a real test and
  a finite Hecke coefficient at level `J`. Suppose the summand `P` has no nonzero vector
  fixed by `J`. Then the compression of the integrated test action to `P` is zero, so
  `S.traceCompression` vanishes. The integrated action sends every vector of `P` into
  `P ∩ (L²)^J`: it preserves `P` because `P` is closed and invariant, and its whole image on
  `L²` lies in the `J`-fixed vectors (`quotientIntegratedAction_mem_levelFixed`). By
  hypothesis this intersection is `0`, so the integrated action is zero on `P`.
* `exists_irreducible_real_le_summand`: if `P` meets the `J`-fixed vectors nontrivially,
  then that intersection contains a nonzero closed subspace `W` that is invariant and
  irreducible under the real translations. This takes `μ₁` and `μ_f` to be Haar measures
  with `μ_f(J) = 1` whose product is the given Haar measure. The intersection is closed and
  invariant under the real translations. Real tests act compactly on it because they do so
  on the `J`-fixed vectors (`compact_realIntegratedAction_levelFixed`). So the Library's
  discrete decomposition theorem `invariantSubspaceDiscreteDecomposition` writes the
  intersection as the closed span of irreducible closed subspaces. That family is nonempty
  because the intersection is nonzero.
* `multiplicityTrace S P W hW hWirr w₀ hw₀ Y` (definition): for a closed subspace `W` that
  is invariant and irreducible under the real translations, a unit vector `w₀ ∈ W`, and a
  bounded operator `Y` on `L²`, the number `tr(p_M ∘ Y ∘ ι_M)`. Here `M` is the
  multiplicity space of `W` in the summand `P`: the closed subspace of `P` of values at
  `w₀` of the bounded intertwiners from `W` into `P` (the Library's `multiplicitySpace`).
  Further, `ι_M` is its inclusion, `p_M` its orthogonal projection, and the trace is the
  Library's `operatorTrace`, which is the total diagonal sum in a chosen Hilbert basis. It
  has the usual basis-independent meaning when the compression is trace class. In
  `traceCompression_eq_mul` the imported factorization theorem obtains this property when
  `X_W ≠ 0`; when `X_W = 0` both sides of that identity vanish.
* `traceCompression_eq_mul`: let `W ≤ P` be a closed subspace invariant and irreducible
  under the real translations, and let `w₀ ∈ W` be a unit vector. Write `X` for the real
  test integrated against `α` with `μ₁`, and `Y` for the finite test `compactFiniteTest`
  integrated against the finite translations with `μ_f`. Write `X_W` for the real test
  integrated against the restriction of `α` to `W`. Assume that the integrated compact
  quotient test and `X_W` are trace class. Then
  `S.traceCompression P B = tr(X_W) · multiplicityTrace S P W hW hWirr w₀ hw₀ Y`, that is,
  `tr(X_W) · tr(p_M ∘ Y ∘ ι_M)`. Here `B` is the integrated compact quotient test.

## Proof of `traceCompression_eq_mul`

The proof applies the Library theorem `L2Factorization.operatorTrace_compression_comp`, with
`E = P` and the family `ℬ` of finite translations. Its hypotheses are checked as follows.

* Finite translations commute with `α` (`quotientRightRegular_real_finite_comm`) and
  preserve `P`. With the real translations, they leave no closed subspace of `P` invariant
  other than `0` and `P` (`summand_irreducible_real_finite`).
* `Y` commutes with every `α a`: the continuous linear map `α a` passes through the Bochner
  integral defining `Y`, and each integrand commutes. `Y` preserves `P`, because `P` is
  closed and invariant, so it contains the integral
  (`NormalizedAverage.integral_mem_of_isClosed`).
* For every intertwiner `T` from `W` into `P`, `X ∘ T = T ∘ X_W`, again by moving `T`
  through the integral.
* Product integration (`productHaarScale_smul_integral`) gives
  `quotientIntegratedAction F = X ∘ Y`. The scale `productHaarScale` is `1` because the
  pushforward of `μ₁ × μ_f` along `orbitProductCoordinates` is the given Haar measure.
* The compression of `X ∘ Y` to `P` is trace class because trace class operators form a
  two-sided ideal (`traceClassIdeal`).

`S.traceCompression P B` is by definition the trace of the compression of `B` to `P`, so
rewriting `B = X ∘ Y` gives the stated product.
