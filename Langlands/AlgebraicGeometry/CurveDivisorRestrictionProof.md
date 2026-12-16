# Lifting sections from an effective divisor on a curve

`Langlands.AlgebraicGeometry.CurveDivisorRestrictionProof` proves both statements in
[`CurveDivisorRestriction`](CurveDivisorRestriction.md). They give the cohomological
input for the interpolation argument in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, proof of Proposition 5.7.2 (printed p. 103). The target of restriction here is
the space of global sections of a cokernel. Identifying it with a product of truncated
local values is a separate step.

## `surjective_of_vanishing`

Let `X` be noetherian of dimension at most one and let `f : A ⟶ M` satisfy `H¹(X, A) = 0`.
The map `f` need not be injective. Write `I = ker (M ⟶ coker f)` for its image and
`p : A ⟶ I` for `Abelian.factorThruImage f`. The proof applies exactness of the long
cohomology sequence (`Modules.H.ker_δ_eq_range_map_g`) twice.

1. For `0 → ker p → A → I → 0`, the connecting map sends `H¹(I)` to `H²(ker p)`.
   The latter vanishes by Grothendieck vanishing
   (`Modules.subsingleton_H_of_topologicalKrullDim_lt`). Hence every element of
   `H¹(I)` comes from `H¹(A)`, which is zero. This proves `H¹(I) = 0`.
2. For `0 → I → M → coker f → 0`, every element of `H⁰(coker f)` now lies in the
   kernel of the connecting map to `H¹(I)`. Each therefore lifts to `H⁰(M)`, as
   required by `SurjectiveOfVanishingStatement`.

## `degree_toModules` and `surjective`

Let `X` be a smooth proper curve over `k` with `H⁰(X, 𝒪_X) = k` and arithmetic genus `g`.
Let `J` be the invertible ideal cutting out `E`, and let `M` be an invertible module.
The lemma `degree_toModules` computes `deg J = -deg E` even without the hypothesis on
`H⁰(X, 𝒪_X)`. Indeed, `IdealSheafData.IsInvertible.degree_dual_toModules` gives
`deg Jᵛ = dim_k Γ(E, 𝒪_E)`, the `finrankΓ` in the statement, and `Modules.degree_dual`
gives `deg Jᵛ = -deg J`.

By `Modules.degree_tensorObj`, the strict degree bound in `SurjectiveStatement` gives
`deg (J ⊗ M) = deg M - deg E ≥ 2g - 1`. Thus `Modules.finrankH_one_eq_zero_of_degree`
and `Module.finrank_zero_iff` give `H¹(J ⊗ M) = 0`.

In this case tensoring the inclusion of `J` with `M` preserves injectivity
(`Modules.mono_whiskerRight`). The proof uses the short exact sequence
`0 → J ⊗ M → 𝒪_X ⊗ M → M|_E → 0` directly. Its connecting map on `H⁰(M|_E)` has zero
target, so each section lifts to a section `y` of `𝒪_X ⊗ M`. Applying the left unitor
`λ_ M` gives a section of `M`. The restriction map in the statement first applies the
inverse unitor, recovering `y`, then the cokernel projection, recovering the given section.
