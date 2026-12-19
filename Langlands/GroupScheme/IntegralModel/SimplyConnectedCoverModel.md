# Reductive models of the simply connected cover of the derived group

Module `Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModel`. It states one
proposition, `Langlands.GroupScheme.SimplyConnectedCoverModelStatement`, and does not prove it.

Throughout, `F` is a nonarchimedean local field with valuation ring `𝒪 = 𝒪[F]`, and a model of
a group scheme `G` over `F` is a `LocalFieldIntegralModel F G`: an affine flat finite-type group
scheme over `𝒪` with an identification of its generic fibre with `G`. A model is reductive when
its `group` satisfies `IsReductive` (smooth and affine with connected reductive geometric
fibres). For a model `𝒢`, `𝒢(𝒪)` denotes `𝒢.integralPoints ⊆ G(F)`, and a model morphism
`𝒢 ⟶ 𝒢'` extending `f : G ⟶ G'` is an element of `𝒢.Hom 𝒢' f`.

## Statement

Data:

- a group scheme `D` over `F` and a reductive model `𝒟` of `D`;
- a maximal torus `t : T ⟶ D` (`IsMaximalTorus t`), a reductive model `𝒯` of `T` and a model
  morphism `𝒯 ⟶ 𝒟` extending `t`;
- homomorphisms `d : D_der ⟶ D` and `π : D_sc ⟶ D_der` with
  `IsSimplyConnectedDerivedCover d π`: `D` is connected reductive, `d` is its derived subgroup
  and `π` is a simply connected cover of `D_der`.

Conclusion: there is

- a reductive model `𝒮` of `D_sc` with a model morphism `𝒮 ⟶ 𝒟` extending `π ≫ d`, such that
  `𝒮(𝒪)` is the preimage of `𝒟(𝒪)` under `(π ≫ d) : D_sc(F) → D(F)`, in the form
  `𝒟.integralPoints.comap (rationalPoints.map (π ≫ d)) = 𝒮.integralPoints`;
- a maximal torus `t' : T' ⟶ D_sc` and a homomorphism `g : T' ⟶ T` with
  `t' ≫ π ≫ d = g ≫ t`, so that `T'` lies over `T`;
- a reductive model `𝒯'` of `T'` with a model morphism `𝒯' ⟶ 𝒮` extending `t'`.

## Origin

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
pp. 144 and 146. There `D = G_η` is the connected centralizer of §4.3 and `K = K_η` is a
hyperspecial subgroup of `G_η(F)` in good position with respect to the maximal torus `T*`. On
p. 144 Waldspurger writes: "Pour tout `L ∈ L^G(R)`, on note `L_sc` l'image réciproque de `L`
dans `G_SC` et `K_{L_sc}` l'image réciproque dans `L_sc(F)` de `K_L = K ∩ L(F)`". For `L = G_η`
this is the preimage `K_SC` of `K` in `G_SC(F)`. On p. 146 he applies the Iwasawa decomposition
`x = luk` with `k ∈ K_SC` and argues "Parce que `K_SC` est en bonne position par rapport à
`L_sc`, ...", that is, he treats `K_SC` as a hyperspecial subgroup of `G_SC(F)` in good position
with respect to a maximal torus over `T*`. The proposition states this in the language of
models: the model `𝒮` exhibits the preimage of `𝒟(𝒪)` as the integral points of a reductive
model of `D_sc`, and the torus model `𝒯'` records the good position.

## Intended proof

This module does not formalize a proof. The intended argument uses the structure theory of
reductive group schemes over the base `𝒪` (Conrad, *Reductive group schemes*, in *Autour des
schémas en groupes*, Panoramas et Synthèses 42–43, 2014).

1. *The cover over `𝒪`.* The reductive `𝒪`-group `𝒟` has a derived group `𝒟_der = D(𝒟)`, a
   semisimple closed normal subgroup scheme whose formation commutes with base change (Conrad,
   Theorem 5.3.1), so its generic fibre is `D_der`. The semisimple `𝒪`-group `𝒟_der` has a
   simply connected central cover `𝒟_sc ⟶ 𝒟_der` (Conrad, Exercise 6.5.2(i)). Its generic
   fibre is a simply connected central cover of `D_der`, so by uniqueness of the simply
   connected central cover it is identified with `π`. Take `𝒮 = 𝒟_sc`; the composite
   `𝒟_sc ⟶ 𝒟_der ⟶ 𝒟` is the model morphism extending `π ≫ d`.
2. *Integral points.* The model morphism gives `𝒮(𝒪) ⊆` the preimage of `𝒟(𝒪)`. Conversely,
   let `x ∈ D_sc(F)` with `y = (π ≫ d)(x) ∈ 𝒟(𝒪)`. The point `y : Spec 𝒪 → 𝒟` has generic
   point in the closed subscheme `𝒟_der`, and `𝒪` is a domain, so `y ∈ 𝒟_der(𝒪)`. The central
   isogeny `𝒟_sc ⟶ 𝒟_der` is finite, hence proper, so by the valuative criterion `x` extends
   to a point of `𝒟_sc(𝒪)` lying over `y`.
3. *The torus.* A homomorphism from the torus `𝒯` to `𝒟` whose generic fibre is a closed
   immersion has trivial kernel and is a closed immersion, so `𝒯` is a maximal torus of `𝒟`.
   Then `𝒯 ∩ 𝒟_der` is a maximal torus of `𝒟_der` (Conrad, Proposition 5.3.4), and its
   preimage `𝒯'` in `𝒟_sc` is a maximal torus of `𝒟_sc`, because the kernel of the cover is a
   central subgroup of multiplicative type (Conrad, Corollary 3.3.5). Take `T'` to be the
   generic fibre of `𝒯'`, `t'` its inclusion in `D_sc`, and `g` the composite
   `T' ⟶ T ∩ D_der ⟶ T`.
