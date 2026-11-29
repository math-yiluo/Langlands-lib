# Smooth vectors fixed by an open subgroup of a commuting factor

Module `Langlands.Representation.Archimedean.SmoothFixedVectors` collects facts about smooth
vectors of a representation restricted to a Lie group factor. They are used for
`G(𝔸) = G(F_∞) · G(𝔸_f)`, where a vector is called smooth when it is a smooth vector of the
restriction to `G(F_∞)` and is fixed by an open subgroup of `G(𝔸_f)`.

| Declaration | Content |
| --- | --- |
| `iteratedLieDerivative_append` | `dπ(Xs ++ Ys) v = dπ(Xs)(dπ(Ys) v)` for the Library's `iteratedLieDerivative` |
| `lieDerivative_fixed` | a bounded operator `T` with `T π(b) = π(b) T` for all `b` that fixes a smooth vector `v` also fixes `dπ(X) v` |
| `iteratedLieDerivative_fixed` | for such `T` and a Lie group `B`, every iterated derivative `dπ(X₁ ⋯ Xₖ) v` is smooth and fixed by `T` |
| `smooth_fixed_apply` | in a group `A` with homomorphisms `i : B → A`, `k : C → A` with commuting images and `A = i(B) k(C)`, if `v` is a smooth vector of `ρ ∘ i` fixed by `ρ(k(l))` for `l` in an open subgroup `L` of `C`, then for every `a ∈ A` the vector `ρ(a) v` is a smooth vector of `ρ ∘ i` fixed by `ρ(k(l))` for `l` in some open subgroup of `C` |

## Proofs

`iteratedLieDerivative_append` is an induction on `Xs` using the defining equation
`iteratedLieDerivative_cons`.

`lieDerivative_fixed`: since `T` commutes with `π` and fixes `v`, the orbit map `b ↦ π(b) v`
equals its composition with `T`. The Library's `lieDerivative` is the manifold derivative of the
orbit map at `1`; the chain rule (`mfderiv_comp`) and the derivative of the continuous linear map
`T` (`ContinuousLinearMap.mfderiv_eq`) give `dπ(X) v = T(dπ(X) v)`.

`iteratedLieDerivative_fixed` is an induction on the list, using the Library's
`isSmoothVector_lieDerivative` for smoothness and `lieDerivative_fixed` for the fixed-point
property.

`smooth_fixed_apply`: write `a = i(b) k(c)`. The orbit map of `ρ(k(c)) v` under `ρ ∘ i` is the
orbit map of `v` followed by the continuous linear map `ρ(k(c))`, because `k(c)` commutes with
`i(B)`; hence `ρ(k(c)) v` is smooth, and the Library's `isSmoothVector_apply` shows that
`ρ(a) v = ρ(i(b)) ρ(k(c)) v` is smooth. For `l ∈ L` the identity
`k(c l c⁻¹) · i(b) k(c) = i(b) k(c) · k(l)` shows that `ρ(a) v` is fixed by `ρ(k(l'))` for
`l'` in the conjugate subgroup `c L c⁻¹`, which is open as the preimage of `L` under the
homeomorphism `x ↦ c⁻¹ x c`.

## Provenance

These are standard facts on smooth vectors, derived here from the Library's
`isSmoothVector_lieDerivative` and `isSmoothVector_apply`. The notion of a smooth vector of a
representation of `G(𝔸)` is the one of `Langlands.Global.CyclicIrreducibleDistributionVectorStatement`
(module `Langlands.Global.AdelicCyclicDistributionVectorReduction`).
