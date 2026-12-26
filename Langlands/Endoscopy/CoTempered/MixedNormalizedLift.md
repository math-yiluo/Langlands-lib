# The induction side from a single twisted operator

Module `Langlands.Endoscopy.CoTempered.MixedNormalizedLift`. It contains two formal facts
about the structure `MixedOperators.Normalized` (module
`Langlands.Endoscopy.CoTempered.MixedOperators`), which packages the induction side of the
mixed comparison of AGIKMS Proposition 4.5.2 (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*, arXiv
2410.13504). No representation theory enters: the facts concern an extension
`0 → U → V → W → 0` of representations of a group `G` (`MixedTransition.Extension`), an
automorphism `θ` of `G`, scalar functions `a`, `b` on `ℂ`, and linear automorphisms `S`
of `U` and `A` of `W`.

`Normalized E θ a b S A` consists of families `middle z` on `V` and `diagonal z` on `U`,
weakly holomorphic at `0` (`MixedTransition.Regular`: every algebraic linear functional of
every orbit is analytic at `0`), with `middle 0` intertwining the `θ`-twisted action,
inducing `A` on the quotient, `diagonal 0 = S`, and
`a z • middle z (j x) = b z • j (diagonal z x)` for `z ≠ 0` near `0`.

Write `ExtendsAtZero f c` (module `Langlands.Endoscopy.ArthurGamma`) for: `f` agrees on a
punctured neighbourhood of `0` with a function analytic at `0` whose value at `0` is `c`.

## `Normalized.ofLift`

Let `M` be a linear endomorphism of `V` with `M (g · x) = θ(g) · M x`, inducing `A` on
the quotient (`q (M x) = A (q x)`) and acting on the submodule as `c • S`
(`M (j x) = c • j (S x)`) for a scalar `c ≠ 0`. Suppose `a z ≠ 0` for `z ≠ 0` near `0`
and `ExtendsAtZero (b / a) c`. Then `Normalized E θ a b S A` holds with the constant middle
family `M` and the diagonal family `v(z) • S`, where `v(z) = a(z) c / b(z)` for `z ≠ 0`
and `v(0) = 1`.

*Proof.* The construction is `Normalized.ofScaled` (module
`Langlands.Endoscopy.CoTempered.MixedNormalized`) with the constant families `M` and `S`
and the scalar `v`. Constant families are regular. Let `g` be analytic at `0` with
`g(0) = c` and `b / a = g` on a punctured neighbourhood of `0`. There `b = g a`, so
`v = c / g` off `0`; at `0` both sides equal `1`. Hence `v` agrees with `c / g` on a full
neighbourhood of `0`, and `c / g` is analytic at `0` because `g(0) = c ≠ 0`. For the
relation, `g` does not vanish near `0` by continuity, so `b(z) = g(z) a(z) ≠ 0` for
`z ≠ 0` near `0`, and
`a(z) • M (j x) = a(z) c • j (S x) = b(z) • (v(z) • j (S x))`.

## `Normalized.middle_zero_apply_j`

Conversely, for every `n : Normalized E θ a b S A`, if `a z ≠ 0` for `z ≠ 0` near `0`
and `ExtendsAtZero (b / a) c`, then `n.middle 0 (j x) = c • j (S x)` for every `x`.

*Proof.* Fix `x` and a linear functional `ℓ` on `V`, and let `g` be as above. The function
`z ↦ ℓ (middle z (j x))` is analytic at `0`, and so is `z ↦ g(z) · (ℓ ∘ j)(diagonal z x)`.
On a punctured neighbourhood of `0`, apply `ℓ` to the relation and divide by `a(z) ≠ 0`,
using `b = g a`: the two functions agree there. Their values at `0` are the limits along
the punctured neighbourhood, so they agree at `0`, which gives
`ℓ (middle 0 (j x)) = c · ℓ (j (S x))` by `diagonal 0 = S` and `g(0) = c`. Linear
functionals separate the points of a vector space (`Module.forall_dual_apply_eq_zero_iff`).

With the two facts, `Normalized E θ a b S A` holds exactly when such an `M` exists, given
the two hypotheses on `a` and `b` and `c ≠ 0`.
