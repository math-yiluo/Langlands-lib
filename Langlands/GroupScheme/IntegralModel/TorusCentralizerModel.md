# Reductive models of centralizers of split tori

Module `Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`. It states one proposition,
`Langlands.GroupScheme.TorusCentralizerModelStatement`, and does not prove it.

Throughout, `F` is a nonarchimedean local field with valuation ring `𝒪 = 𝒪[F]`, and a model of
a group scheme `G` over `F` is a `LocalFieldIntegralModel F G`: an affine flat finite-type group
scheme over `𝒪` with an identification of its generic fibre with `G`. A model is reductive when
its `group` satisfies `IsReductive` (smooth and affine with connected reductive geometric
fibres); its integral points then form a hyperspecial subgroup of `G(F)`. For a model `𝒢`,
`𝒢(𝒪)` denotes `𝒢.integralPoints ⊆ G(F)`, and a model morphism `𝒢 ⟶ 𝒢'` extending
`f : G ⟶ G'` is an element of `𝒢.Hom 𝒢' f`.

## Statement

Data:

- group schemes `D` and `R` over `F` and a reductive model `𝒟` of `D`;
- a maximal torus `t : T ⟶ D` (`IsMaximalTorus t`), a reductive model `𝒯` of `T` and a model
  morphism `𝒯 ⟶ 𝒟` extending `t`;
- a homomorphism `r : R ⟶ D` and `tR : T ⟶ R` with `tR ≫ r = t`, so `R` contains `T`;
- a split torus `A` (`IsSplitTorus A`) with `a : A ⟶ R` such that the centralizer
  `torusCentralizer (a ≫ r)` of `A` in `D` is represented by `r`; so `R = Z_D(A)`.

Conclusion: there is a reductive model `ℛ` of `R`, a model morphism `ℛ ⟶ 𝒟` extending `r`, and
`𝒟(𝒪) ∩ R(F) = ℛ(𝒪)`, in the form
`𝒟.integralPoints.comap (rationalPoints.map r) = ℛ.integralPoints`.

## Origin

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3,
pp. 142–143: for a Levi subgroup `R` of the connected centralizer `G_η` with `T* ⊆ R`, where the
hyperspecial subgroup `K_η` of `G_η(F)` is the fixer of a hyperspecial point in the apartment of
the maximal split subtorus of `T*`, "Posons `K_R = K ∩ R(F)`. C'est un sous-groupe
hyperspécial de `R(F)`" (p. 143). The proposition is that remark in the language of models: the
model `ℛ` exhibits `K_R` as a hyperspecial subgroup. A Levi subgroup of `D` containing `T` is
the centralizer of the split part `A` of its centre, which is the form used here.

Intended proof (not formalized in this module). Since `R = Z_D(A)`, the torus `A` is central in
`R`, so it commutes with `T`; the product of `A` and `T` is a torus containing `T`, hence equal
to `T` by maximality, so `A ⊆ T`. As `A` is split, it has a cocharacter `ν` with
`Z_D(ν) = Z_D(A)` (avoid the finitely many weights of `A` on the Lie algebra of `D`). The torus
`𝒯` splits over an unramified extension, so `ν` extends to a cocharacter `λ` of `𝒯` over `𝒪`, and
hence of `𝒟`. Take `ℛ = Z_𝒟(λ)`: by the dynamic method (Conrad, *Reductive group schemes*,
2014, §4.1, Theorem 4.1.7) it is a smooth closed subgroup scheme of `𝒟`, its fibres are
centralizers of tori in connected reductive groups and so are connected reductive, and its
generic fibre is `Z_D(ν) = R`. As `ℛ` is closed in `𝒟` and flat over `𝒪`, it is the schematic
closure of `R` in `𝒟`, so `ℛ(𝒪) = 𝒟(𝒪) ∩ R(F)`.
