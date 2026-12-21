# Proof of the comparison of normalizations for the maximal reflection

The module `Langlands.Endoscopy.CoTempered.NormalizerComparisonProof` proves
`normalizerComparison : NormalizerComparisonStatement.{u, v}`, the statement of
`Langlands.Endoscopy.CoTempered.NormalizerComparison`: under its hypotheses,
`e(s) R(s) = κ(s) L(w̃) ∘ F_s(D, w̃⁻¹Dw̃)` for every `s` in a punctured
neighbourhood of `0`. Notation is that of the statement's Markdown; `N(s)`
denotes `(titsLift D ls ε hw).normalizedOperator (π s) (F s) (κ s)`.

## Auxiliary lemmas

- `sections_ext`: two sections of an induced representation are equal if
  `D.eval` gives the same value at every point of `G`.
- `eq_of_dual`: two vectors of a complex vector space are equal if every linear
  form takes the same value on them (`Module.forall_dual_apply_eq_zero_iff`).
- `eq_zero_of_meromorphicOn`: the identity theorem in the form used here. If
  `d` is meromorphic on a preconnected set `S`, vanishes on a neighbourhood of a
  point `a ∈ S`, and is analytic at `s ∈ S`, then `d(s) = 0`. The order of `d`
  at `a` is `⊤`; Mathlib's
  `MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected` carries this to
  `s`, so `d` vanishes on a punctured neighbourhood of `s`, and continuity at `s`
  gives `d(s) = 0`.

## The proof of `normalizerComparison`

1. On the region `A`. For `s ∈ A`, the field `integral` of `Normalized` gives
   `J(s)` with `R(s) f = r(s)⁻¹ J(s) f`, and hypothesis 4 gives `J'(s)` with
   `F_s(D, Q) f = r_A(s)⁻¹ J'(s) f`. The Library theorem `weylDecomposition`
   (module `Langlands.Endoscopy.GenericIntertwining.WeylDecompositionProof`)
   gives `J(s) = L(w̃) ∘ J'(s)`. Unfolding `Lift.normalizedOperator` and
   `Lift.Transports.left`, and using `e(s) r(s)⁻¹ = κ(s) r_A(s)⁻¹`, gives
   `e(s) R(s) f = N(s) f` for every section `f`.
2. Coefficients at analytic points of `S`. Fix a flat family `Φ`, a point `g`
   and a linear form `ω`, and set
   `d(z) = e(z) · coeff R Φ g ω z − coeff N Φ g ω z`. It is meromorphic on `S`,
   since `e` is analytic there and both coefficients are meromorphic on `S`
   (fields `meromorphicOn` of `Normalized`, and hypothesis 7). Pick `a ∈ A`
   (field `nonempty`). Since `A` is open, `d` vanishes on a neighbourhood of
   `a` by step 1. `S` is preconnected (field `connected`), so
   `eq_zero_of_meromorphicOn` gives `d(s) = 0` at every `s ∈ S` at which both
   coefficients are analytic.
3. The punctured neighbourhood. `S \ {0}` belongs to the punctured
   neighbourhood filter of `0`, because `S` is open and contains `0`. Intersect
   it with the punctured neighbourhood of hypothesis 9. For `s` in the
   intersection and a section `f` of `I_P(π_s)`, hypothesis 8 gives a flat
   family `Φ` with `Φ(s) = f`. By `sections_ext` and `eq_of_dual` it suffices
   to compare `ω((e(s) R(s) f)(x))` and `ω((N(s) f)(x))` for every `x ∈ G` and
   every linear form `ω`. These are `e(s) · coeff R Φ x ω s` and
   `coeff N Φ x ω s`, which agree by step 2, as both coefficients are analytic
   at `s` by hypothesis 9.

The proof does not use the fields of `Continued` that `Normalized` extends; it
uses the integral formula on `A`, the meromorphy on `S`, and the shape of `S`.
