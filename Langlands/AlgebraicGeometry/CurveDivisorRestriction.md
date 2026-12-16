# Restriction of sections to an effective divisor on a curve

Module: `Langlands.AlgebraicGeometry.CurveDivisorRestriction`.

## Mathematical origin

In the proof of Proposition 5.7.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(Publ. Math. IHÉS 111 (2010); printed p. 103), the codimension estimate for the
`δ`-strata of the Hitchin base rests on the following input: for `deg D` large, the linear
map

`𝒜 ⟶ ∏_{i=1}^n 𝔠(Ō_{x_i} / ε^{N_i} Ō_{x_i})`

from the space of global sections to the truncated local values at distinct points is
surjective. Ngô states it without proof. Its cohomological content is the classical fact
that a line bundle `M` on a curve surjects on global sections onto its restriction to an
effective divisor `E` as soon as `H¹(X, M(-E)) = 0`, which holds when
`deg M - deg E > 2g - 2`. This module states that fact in two forms; they are derived
statements supporting Ngô's argument, not statements printed in the source.

## `SurjectiveOfVanishingStatement`

For every scheme `X` that is noetherian (`IsNoetherian X`) with
`topologicalKrullDim X ≤ 1`, every morphism `f : A ⟶ M` of `𝒪_X`-modules with
`H¹(X, A) = 0` (stated as `Subsingleton (A.H 1)`, the first sheaf cohomology of the
Weil-conjectures cohomology API) induces a surjection
`H⁰(X, M) ⟶ H⁰(X, coker f)`, the map `Scheme.Modules.H.map (cokernel.π f) 0`.

No flatness or exactness on the left is assumed. Mathematically: with `I` the image of `f`,
the exact sequence `0 ⟶ I ⟶ M ⟶ coker f ⟶ 0` reduces surjectivity to `H¹(X, I) = 0`, and
`H¹(X, A) ⟶ H¹(X, I)` is surjective because `H²` vanishes on a noetherian space of
dimension at most one (Grothendieck vanishing). The statement applies in particular to
`A = J ⊗ F ⟶ F` for an ideal sheaf `J` and any module `F`, for instance a locally free one,
where the cokernel is the restriction `F|_{V(J)}`.

## `SurjectiveStatement`

Hypotheses, quantified over a universe `u`:

- `k` a field and `X` a scheme over `Spec k` whose structure morphism is smooth of relative
  dimension one and proper;
- `Scheme.GlobalSectionsBijective k X`: the map `k ⟶ H⁰(X, 𝒪_X)` is bijective (for smooth
  proper `X` this holds when `X` is geometrically connected);
- `J : X.IdealSheafData` with `J.IsInvertible`, the ideal sheaf `𝒪_X(-E)` of an effective
  Cartier divisor `E`; `deg E` is `(J.subschemeι ≫ X ↘ Spec k).finrankΓ`, the
  `k`-dimension of the functions on the closed subscheme `V(J)`;
- `M` an invertible `𝒪_X`-module, with degree `M.degree k` (the Weil API degree,
  `χ(M) - χ(𝒪_X)`);
- `g = Scheme.arithmeticGenus k X = dim_k H¹(X, 𝒪_X)`, and the inequality
  `2g - 2 < deg M - deg E`.

Conclusion: the map on `H⁰` induced by
`(λ_ M).inv ≫ cokernel.π (J.toModulesι ▷ M) : M ⟶ coker (J ⊗ M ⟶ 𝒪_X ⊗ M)` is
surjective, that is, every global section of `M|_E` lifts to a global section of `M`.

When `E = Σ N_i x_i` for distinct rational points `x_i`, the target is the product over `i`
of the truncated stalks `M_{x_i} / 𝔪_{x_i}^{N_i} M_{x_i}`; that identification is not part
of this module.

## Scope

This file states the two results and does not prove them. Both are stated for a single
scheme over a single field; uniformity in the base field, as needed for the Hitchin base
over an algebraic closure, comes from applying them to the base change of the curve.
