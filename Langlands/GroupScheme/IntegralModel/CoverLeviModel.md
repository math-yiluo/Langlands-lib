# Reductive models of preimages of Levi subgroups in the simply connected cover

Module `Langlands.GroupScheme.IntegralModel.CoverLeviModel`. It states one proposition,
`Langlands.GroupScheme.CoverLeviModelStatement`, and does not prove it.

Throughout, `F` is a nonarchimedean local field with valuation ring `𝒪 = 𝒪[F]`. A model of a
group scheme `G` over `F` is a `LocalFieldIntegralModel F G`. A model is reductive when its
`group` satisfies `IsReductive`. For a model `𝒢`, `𝒢(𝒪)` denotes the subgroup
`𝒢.integralPoints` of `G(F)`. A model morphism `𝒢 ⟶ 𝒢'` extending `f : G ⟶ G'` is an
element of `𝒢.Hom 𝒢' f`. These conventions are the same as in
`Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`.

## Statement

Data:

- a group scheme `D` over `F` and a reductive model `𝒟` of `D`;
- a maximal torus `t : T ⟶ D` (`IsMaximalTorus t`), a reductive model `𝒯` of `T` and a model
  morphism `𝒯 ⟶ 𝒟` extending `t`;
- maps `d : D_der ⟶ D` and `π : D_sc ⟶ D_der` with `IsSimplyConnectedDerivedCover d π`. So `D` is
  connected reductive, `d` is its derived subgroup and `π` is the simply connected cover of
  `D_der` (module `Langlands.GroupScheme.SimplyConnected.DerivedCover`);
- a homomorphism `l : L ⟶ D` and `tL : T ⟶ L` with `tL ≫ l = t`, and a split torus `A` with
  `a : A ⟶ L` such that `torusCentralizer (a ≫ l)` is represented by `l`. So `L = Z_D(A)` is a
  Levi subgroup of `D` containing `T`;
- a homomorphism `r : R ⟶ L` and `tR : T ⟶ R` with `tR ≫ r = tL`, and a split torus `B` with
  `b : B ⟶ R` such that `torusCentralizer (b ≫ r ≫ l)` is represented by `r ≫ l`. So
  `R = Z_D(B)` is a Levi subgroup of `D` with `T ⊆ R ⊆ L`;
- homomorphisms `ls : L_sc ⟶ D_sc` and `rs : R_sc ⟶ L_sc`. Here `ls` represents the preimage
  `(SubgroupFunctor.range l).comap (π ≫ d)` of `L` in `D_sc`, and `rs ≫ ls` represents the
  preimage `(SubgroupFunctor.range (r ≫ l)).comap (π ≫ d)` of `R`.

Conclusion: there are reductive models `ℒ` of `L_sc` and `ℛ` of `R_sc` and a model morphism
`ℛ ⟶ ℒ` extending `rs`, such that

- `ℒ(𝒪)` is the preimage of `𝒟(𝒪)` in `L_sc(F)`. In Lean this reads
  `𝒟.integralPoints.comap (rationalPoints.map (ls ≫ π ≫ d)) = ℒ.integralPoints`;
- `ℛ(𝒪) = R_sc(F) ∩ ℒ(𝒪)`. In Lean this reads
  `ℒ.integralPoints.comap (rationalPoints.map rs) = ℛ.integralPoints`.

## Origin

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
pp. 144 and 147. In §4.3–4.4, `D = G_η` is the connected centralizer, `R` is a Levi subgroup
containing the maximally split maximal torus `T*`, and `K = K_η` is hyperspecial in good
position with respect to `T*`. On p. 144 Waldspurger writes: "Pour tout `L ∈ L^G(R)`, on note
`L_sc` l'image réciproque de `L` dans `G_SC` et `K_{L_sc}` l'image réciproque dans `L_sc(F)` de
`K_L = K ∩ L(F)`". On p. 147 he uses the weight `v^{L_sc}_{R_sc}` on `L_sc(F)`, which is built
from Iwasawa heights with respect to `K_{L_sc}`. This uses without comment that `K_{L_sc}` is
a hyperspecial subgroup of `L_sc(F)` in good position with respect to `R_sc`. The proposition
states this in the language of models: the models `ℒ` and `ℛ` exhibit `K_{L_sc}` and
`K_{L_sc} ∩ R_sc(F)` as the integral points of reductive models.

## Intended proof

This module does not formalize a proof. The intended argument runs as follows.

1. *Levi subgroups of `𝒟`.* As in `TorusCentralizerModelStatement`, the split tori `A` and `B`
   are central in `L` and `R`, so both lie in `T`. Choose cocharacters `ν_A`, `ν_B` with
   `Z_D(ν_A) = L` and `Z_D(ν_B) = R`. Both extend to cocharacters of `𝒯`, hence of `𝒟`, over
   `𝒪`. Their centralizers `ℒ_D`, `ℛ_D ⊆ 𝒟` are reductive closed subgroup schemes with generic
   fibres `L` and `R` (Conrad, *Reductive group schemes*, 2014, §4.1, Theorem 4.1.7). As closed
   `𝒪`-flat subschemes of `𝒟`, they are the schematic closures of `L` and `R`, so
   `ℛ_D ⊆ ℒ_D`.
2. *The cover over `𝒪`.* The reductive `𝒪`-group `𝒟` has a semisimple derived group `𝒟_der`
   (Conrad 2014, Theorem 5.3.1), a closed normal subgroup scheme with generic fibre `D_der`.
   `𝒟_der` has a simply connected central cover `𝒟_sc ⟶ 𝒟_der` (Conrad 2014, Exercise 6.5.2).
   The generic fibre of this cover is a simply connected central cover of `D_der`. By
   uniqueness of the simply connected central cover, it is identified with `π`.
3. *Preimages.* The preimages `ℒ` and `ℛ` of `ℒ_D` and `ℛ_D` in `𝒟_sc` are the centralizers
   in `𝒟_sc` of the corresponding tori. So they are reductive, with generic fibres `L_sc` and
   `R_sc`, and `ℛ ⊆ ℒ` is a closed subgroup scheme. This gives the model morphism `ℛ ⟶ ℒ`.
4. *Integral points.* Let `x ∈ L_sc(F)` with image `y ∈ 𝒟(𝒪)`. Then `y ∈ D_der(F)`, and
   `𝒟_der` is closed in `𝒟`, so `y ∈ 𝒟_der(𝒪)`. The isogeny `𝒟_sc ⟶ 𝒟_der` is finite, hence
   proper, so by the valuative criterion `x` extends to a point of `𝒟_sc(𝒪)`. That point lies
   in the closed subscheme `ℒ`, because its generic point lies in `L_sc`. The reverse
   inclusion is clear. Likewise `ℛ(𝒪) = R_sc(F) ∩ ℒ(𝒪)`, because `ℛ` is closed in `ℒ`.
