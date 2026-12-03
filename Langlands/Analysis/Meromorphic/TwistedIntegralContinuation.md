# Meromorphic continuation of exponentially twisted integrals

Module `Langlands.Analysis.Meromorphic.TwistedIntegralContinuation` treats
functions of the form

`J(ω) = ∑_{j ∈ s} ∫ f_j(x) e^{ω(H_j(x))} dμ_j(x)`,  `ω ∈ Hom_ℝ(E, ℂ)`,

where `E` is a real vector space, `s` is a finite index set, and
`H_j : α_j → E`. It also treats the values of their meromorphic continuation.
The module has no automorphic input.

The motivating examples are the `ω`-twisted truncated inner products of
Lapid's §5.2 (registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, printed p.320,
PDF p.329), after Jacquet–Lapid–Rogawski (H. Jacquet, E. Lapid,
J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12 (1999),
173–240, cited there as [JLR99]). Lapid states that the integral defining
`I(φ, ψ, T, ω)` converges for `Re ω` in a translate of the negative chamber.
He also states that it admits a meromorphic continuation in `ω`, and defines
the regularized inner product as the value of that continuation. This
module proves the general facts behind such a definition:

- the value of the continuation at a point is unique;
- the set of points with a value is open, and the value is holomorphic on it;
- values combine linearly.

## Provenance

Internal. Each result is a standard fact: differentiation under the integral
sign, convexity of the region of absolute convergence of a Laplace-type
integral (from the convexity of `exp`), and the identity theorem. The
identity theorem is used in the several-variable form of
`Langlands.Analysis.Meromorphic.ContinuationUniqueness` and
`Langlands.Analysis.Meromorphic.IdentityTheorem`. Holomorphy and meromorphy
on a complex vector space without a chosen topology are taken "in linear
coordinates", as in `Langlands.Analysis.Meromorphic.LinearCoordinates`.

## Differentiation under the integral sign in `ℂⁿ` (section `Flat`)

- `pairingCLM n : ℂⁿ →L[ℂ] (ℂⁿ →L[ℂ] ℂ)` is the pairing
  `(c, z) ↦ ∑_k c_k z_k`. `pairingCLM_apply` gives its value.
- `unitDirections n` is the finite set of test directions: `0` and the
  vectors `w e_k` with `w ∈ {1, -1, i, -i}`. Each has norm at most `1`
  (`norm_le_one_of_mem_unitDirections`).
- `exists_mem_unitDirections_norm_le`: every `c ∈ ℂⁿ` has a test direction
  `u` with `‖c‖ ≤ 2 Re ⟨c, u⟩`. Proof: take `u` maximizing `Re ⟨c, u⟩`.
  The directions `±e_k` and `±i e_k` bound `|Re c_k|` and `|Im c_k|` by
  this maximum, which is nonnegative because `0` is a direction. The sup
  norm is then at most `|Re c_k| + |Im c_k|` for the worst `k`.
- `norm_mul_exp_re_pairing_le`, the domination estimate. Suppose
  `‖z - z₀‖ ≤ r` and `2(δ + ‖pairingCLM n‖ r) ≤ ρ`. Then
  `‖c‖ e^{Re⟨c, z⟩} ≤ δ⁻¹ ∑_u e^{Re⟨c, z₀ + ρ u⟩}`, the sum running over
  the test directions. Proof: `‖c‖ ≤ δ⁻¹ e^{δ‖c‖}` and
  `Re⟨c, z⟩ ≤ Re⟨c, z₀⟩ + ‖pairingCLM n‖ r ‖c‖`. Together with
  `‖c‖ ≤ 2 Re⟨c, u⟩` for a suitable test direction `u`, the exponent is at
  most `Re⟨c, z₀ + ρ u⟩`.
- `differentiableOn_integral_mul_cexp_pairing`. Let `c : α → ℂⁿ` be almost
  everywhere strongly measurable, and let `f(x) e^{⟨c(x), z⟩}` be integrable
  for every `z` in an open set `O ⊆ ℂⁿ`. Then
  `z ↦ ∫ f(x) e^{⟨c(x), z⟩} dμ(x)` is complex differentiable on `O`.
  Proof: Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le`. Fix
  `z₀ ∈ O` and a closed ball of radius `ρ` around it inside `O`. Set
  `δ = ρ/4` and `r = ρ/(4(‖pairingCLM n‖ + 1))`. On the ball of radius
  `r`, the derivative `f(x) e^{⟨c(x), z⟩} ⟨c(x), ·⟩` is dominated by
  `‖pairingCLM n‖ δ⁻¹ ∑_u ‖f(x) e^{⟨c(x), z₀ + ρ u⟩}‖`, by the
  domination estimate. This bound is integrable because every
  `z₀ + ρ u` lies in `O`.

## Continuation from a convex region of holomorphy (section `Abstract`)

Here `X` is a complex vector space, `J : X → ℂ` and `C ⊆ X`.

- `IsConvexHolomorphicOn J C` (a predicate) holds when, for every complex
  linear isomorphism `e : ℂⁿ ≃ X`, the set `e ⁻¹' C` is convex and `J ∘ e`
  is complex differentiable on its interior.
- `HasContinuationValue J C ω₀ v` (a predicate) says that `v` is a value at
  `ω₀` of the meromorphic continuation of `J` from `C`. That is, there are
  `I : X → ℂ`, a set `U ∋ ω₀` and a nonempty set `W` with these properties:
  `I` is meromorphic in linear coordinates with domain of holomorphy `U`
  (`IsMeromorphicInCoordinatesOn`), `W` is open in linear coordinates,
  `W ⊆ C`, `I = J` on `W`, and `I ω₀ = v`. Take `J` to be a twisted
  integral and `C` its set of absolute convergence. This is then the shape
  of the existence clause in Lapid's definition of the regularized inner
  product.
- `IsConvexHolomorphicOn.congr` and `HasContinuationValue.congr`: both
  notions depend only on the values of `J` on `C`.
- `hasContinuationValue_of_mem`: a continuation `I` with domain `U` gives
  the value `I ω` at every `ω ∈ U`.
- `IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn` compares the
  continuation with `J` on coordinate-open subsets of `C`. Let `I` be meromorphic
  in coordinates with domain of holomorphy `U` and agree with `J` on a nonempty set `W ⊆ C`
  open in coordinates. Then `I = J` on `U ∩ W'` for every set `W' ⊆ C` open
  in coordinates.
  Proof: fix the coordinates `e` of a basis of `X`. The set
  `Ω = interior (e ⁻¹' C)` is open and convex, hence connected. It contains
  `e ⁻¹' W` and `e ⁻¹' W'`. Apply `eq_of_hasLocalDenominators` on `Ω` to
  `I ∘ e` (local denominators from `IsMeromorphicOn`, holomorphic on the
  dense open set `e ⁻¹' U`) and `J ∘ e` (holomorphic on `Ω`, denominator
  `1`). The two agree near a point of `e ⁻¹' W`, so they agree on
  `Ω ∩ e ⁻¹' U`.
- `IsConvexHolomorphicOn.eq_of_continuations`: two continuations of `J`
  from `C` agree wherever both are holomorphic. Proof: by the previous
  result the first agrees with `J`, and so with the second, on the domain
  of the first intersected with the region `W₂` of the second. Conclude with
  the identity theorem for meromorphic functions,
  `IsMeromorphicOn.eq_of_eqOn_isOpen`.
- `HasContinuationValue.unique` gives uniqueness of the continuation value at a point
  under `IsConvexHolomorphicOn J C`, which requires convexity of `C` and holomorphy
  of `J` on its interior in each complex linear coordinate system.
- `isMeromorphicOn_union_of_differentiableOn`: extension by a holomorphic
  function in `ℂⁿ`. Let `f` be meromorphic with domain of holomorphy `U`, let
  `f'` agree with `f` on `U`, and let `f'` be holomorphic on an open set `O`.
  Then `f'` is meromorphic with domain of holomorphy `U ∪ O`. Proof: the local
  denominators `g` of `f` also serve for `f'`. The identity `g f' = h` holds
  on `U`. On `O ∩ W` both sides are continuous and agree on the dense subset
  `O ∩ W ∩ U`, so they agree on all of `O ∩ W`.
- `IsMeromorphicInCoordinatesOn.union_of_differentiableOn`: the same
  statement in linear coordinates on `X`, for a set `O` open in coordinates
  on which `I'` is holomorphic in coordinates.
- `HasContinuationValue.of_mem_isOpen` gives continuation values on coordinate-open
  subsets of the region of convergence. Assume `IsConvexHolomorphicOn J C`, and
  suppose the continuation of `J` from `C` has a value at some point.
  Then every point `ω₀` of a set `W ⊆ C` open in coordinates has the
  continuation value `J ω₀`.
  Proof: let `I`, with domain `U`, be the given continuation. Glue `J` on `W`
  and `I` off `W` into `I'`. By
  `IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn`, `I = J` on
  `U ∩ W`, so `I' = I` on `U`. Since `I'` is holomorphic on `W`, it is
  meromorphic with domain `U ∪ W` by the previous result, and it agrees with
  `J` on `W`.
  The hypothesis that some value exists is needed. `IsMeromorphicOn`
  requires a dense domain of holomorphy and local denominators at every
  point of `ℂⁿ`, so a continuation is global.
- `choose_eq_of_hasContinuationValue`: the function that chooses a value
  where one exists, and `0` elsewhere, takes the continuation value. The
  existence predicate `P` may be any predicate equivalent to
  `HasContinuationValue J C`, with any decidability instance.
- `isOpen_preimage_setOf_hasContinuationValue`: the set of points with a
  continuation value is open in linear coordinates. It is the union of the
  domains of holomorphy of the continuations.
- `isHolomorphicInCoordinatesOn_of_hasContinuationValue`, for `X`
  finite-dimensional: a function `R` that takes the continuation value at
  every point having one is holomorphic in linear coordinates on the set of
  such points. Near such a point it agrees with a continuation `I` on the
  open set `U`, where `I` is holomorphic.
- `hasContinuationValue_sum` treats linear combinations when `X` is finite-dimensional.
  For `k ∈ s`, assume `IsConvexHolomorphicOn (J k) (C k)` and that the continuation
  of `J k` from `C k` has value `v k` at `ω₀`. Let `W` be a nonempty set,
  open in coordinates, contained in every `C k` and in `C'`. If
  `J' = ∑_k d_k J_k` on `W`, then `∑_k d_k v_k` is the continuation value
  of `J'` from `C'` at `ω₀`.
  Proof: the continuation is `∑_k d_k I_k` on `⋂_k U_k`, which is open and
  dense in coordinates. It agrees with `J'` on `W ∩ ⋂_k U_k`: this set is
  nonempty, and each `I_k = J_k` there by
  `IsConvexHolomorphicOn.eq_of_isMeromorphicInCoordinatesOn`.
- `hasContinuationValue_sum₂` is the same statement for a family `J a b`
  indexed by two finite types, with `J' = ∑_{a,b} d_{ab} J_{ab}` on `W` and
  value `∑_{a,b} d_{ab} v_{ab}`. It is `hasContinuationValue_sum` over the
  product type, with the sum split by `Finset.sum_product`. This is the form
  used for sesquilinearity of a regularized inner product.

## Twisted integrals over a real vector space (section `Twisted`)

Here `E` is a real vector space and the parameters are
`ω ∈ Hom_ℝ(E, ℂ) = E →ₗ[ℝ] ℂ`.

- `aestronglyMeasurable_mul_cexp_of_integrable`. Suppose every
  complex-valued real linear form of `H` is almost everywhere strongly
  measurable, and `f e^{ω₁(H)}` is integrable. Then `f e^{ω(H)}` is almost
  everywhere strongly measurable for every `ω`, being the product of
  `f e^{ω₁(H)}` and `e^{(ω - ω₁)(H)}`.
- `linearEquiv_apply_eq_pairingCLM`: in linear coordinates
  `e : ℂⁿ ≃ Hom_ℝ(E, ℂ)`, the value `(e z)(h)` is the pairing of `z` with
  `(e(e_k)(h))_k`.
- `convex_preimage_setOf_integrable_mul_cexp`: the set of `ω` at which
  `f e^{ω(H)}` is integrable is convex in every linear coordinate system.
  Proof: for `a, b ≥ 0` with `a + b = 1`, the convexity of `exp` gives
  `|f| e^{a Re ω₁(H) + b Re ω₂(H)} ≤ a |f| e^{Re ω₁(H)} + b |f| e^{Re ω₂(H)}`.
- `isConvexHolomorphicOn_sum_integral_mul_cexp`. Let
  `J(ω) = ∑_{j ∈ s} ∫ f_j e^{ω(H_j)} dμ_j`, and let `C` be the set of `ω` at
  which all these integrals converge absolutely. Suppose every
  complex-valued real linear form of each `H_j` is almost everywhere
  strongly measurable. Then `IsConvexHolomorphicOn J C`. Convexity is
  convexity of a finite intersection. Holomorphy follows from
  `differentiableOn_integral_mul_cexp_pairing`, applied on the open set
  `interior (e ⁻¹' C)` with `c(x) = (e(e_k)(H_j(x)))_k`.

When a twisted integral is written in another form, for example as an
iterated integral that equals `J` on `C` by Fubini's theorem, the
`congr` lemmas transfer `IsConvexHolomorphicOn` and `HasContinuationValue`
to it.
