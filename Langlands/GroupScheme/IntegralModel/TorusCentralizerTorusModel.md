# Reductive models of centralizers of split tori, containing the torus model

Module `Langlands.GroupScheme.IntegralModel.TorusCentralizerTorusModel`. It states one
proposition, `Langlands.GroupScheme.TorusCentralizerTorusModelStatement`, and does not prove
it. The proposition is `Langlands.GroupScheme.TorusCentralizerModelStatement` (module
`Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`) with one more conclusion: the
model of the centralizer can be chosen so that the given torus model maps to it.

Throughout, `F` is a nonarchimedean local field with valuation ring `𝒪 = 𝒪[F]`, and a model of
a group scheme `G` over `F` is a `LocalFieldIntegralModel F G`: an affine flat finite-type group
scheme over `𝒪` with an identification of its generic fibre with `G`. A model is reductive when
its `group` satisfies `IsReductive` (smooth and affine with connected reductive geometric
fibres). For a model `𝒢`, `𝒢(𝒪)` denotes `𝒢.integralPoints ⊆ G(F)`, and a model morphism
`𝒢 ⟶ 𝒢'` extending `f : G ⟶ G'` is an element of `𝒢.Hom 𝒢' f`.

## Statement

Data (the same as for `TorusCentralizerModelStatement`):

- group schemes `D` and `R` over `F` and a reductive model `𝒟` of `D`;
- a maximal torus `t : T ⟶ D` (`IsMaximalTorus t`), a reductive model `𝒯` of `T` and a model
  morphism `𝒯 ⟶ 𝒟` extending `t`;
- a homomorphism `r : R ⟶ D` and `tR : T ⟶ R` with `tR ≫ r = t`, so `R` contains `T`;
- a split torus `A` (`IsSplitTorus A`) with `a : A ⟶ R` such that the centralizer
  `torusCentralizer (a ≫ r)` of `A` in `D` is represented by `r`; so `R = Z_D(A)`.

Conclusion: there is a reductive model `ℛ` of `R` such that

- there is a model morphism `ℛ ⟶ 𝒟` extending `r`;
- `𝒟(𝒪) ∩ R(F) = ℛ(𝒪)`, in the form
  `𝒟.integralPoints.comap (rationalPoints.map r) = ℛ.integralPoints`;
- there is a model morphism `𝒯 ⟶ ℛ` extending `tR`.

## Origin

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3,
pp. 142–143: for a Levi subgroup `R` of the connected centralizer `G_η` with `T* ⊆ R`, where the
hyperspecial subgroup `K_η` of `G_η(F)` is in good position with respect to `T*`, "Posons
`K_R = K ∩ R(F)`. C'est un sous-groupe hyperspécial de `R(F)`" (p. 143). The first two
conclusions are that remark in the language of models, as in `TorusCentralizerModelStatement`.
The third conclusion records that `K_R` is again in good position with respect to `T*`: the
torus model `𝒯` of `T*` that witnesses the good position of `K_η` also maps to the model of
`R`. In §4.4 (p. 144) the subgroups `K_L` and their preimages `K_{L_sc}` are used for Levi
subgroups `L ⊇ R`, so this good position is needed for `R` as well as for `G_η`. A Levi subgroup of `D` containing `T` is
the centralizer of the split part `A` of its centre, which is the form used here.

## Intended proof

This module does not formalize a proof. The intended argument is that of
`TorusCentralizerModelStatement`, with one more observation at the end.

1. Since `R = Z_D(A)`, the torus `A` is central in `R`, so it commutes with `T`; the product of
   `A` and `T` is a torus containing `T`, hence equal to `T` by maximality, so `A ⊆ T`. As `A`
   is split, it has a cocharacter `ν` with `Z_D(ν) = Z_D(A)` (avoid the finitely many weights
   of `A` on the Lie algebra of `D`).
2. The torus `𝒯` splits over an unramified extension, so `ν` extends to a cocharacter `λ` of
   `𝒯` over `𝒪`, and hence of `𝒟`. Take `ℛ = Z_𝒟(λ)`: by the dynamic method (Conrad,
   *Reductive group schemes*, 2014, §4.1, Theorem 4.1.7) it is a smooth closed subgroup scheme
   of `𝒟`, its fibres are centralizers of tori in connected reductive groups and so are
   connected reductive, and its generic fibre is `Z_D(ν) = R`. As `ℛ` is closed in `𝒟` and
   flat over `𝒪`, it is the schematic closure of `R` in `𝒟`, so `ℛ(𝒪) = 𝒟(𝒪) ∩ R(F)`.
3. Since `λ` factors through the commutative group `𝒯`, every point of `𝒯` centralizes `λ`,
   so the morphism `𝒯 ⟶ 𝒟` factors through the closed subgroup `ℛ = Z_𝒟(λ)`. Its generic
   fibre is the factorization of `t` through `r`, which is `tR` because `r` is a monomorphism.
