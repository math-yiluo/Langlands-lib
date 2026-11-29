# Surjective homomorphisms of abelian varieties have quasi-sections

`Langlands.AbelianScheme.SurjectiveHomQuasiSectionStatement` states that a
surjective homomorphism of abelian varieties over a field has a right
inverse up to multiplication by a positive integer. The module states the
proposition and does not prove it.

## Statement

The universe is `u`. For every field `k` in universe `u`, all abelian
schemes `A` and `B` over `Spec k` (abelian varieties over `k`) and every
homomorphism `f : A ⟶ B` such that `Surjective (hom f)` (the morphism of
schemes underlying `f` is surjective), there are a homomorphism `g : B ⟶ A`
and a natural number `n` with `0 < n` and

`g ≫ f = n • 𝟙 B`.

Composition is written in diagrammatic order, so `g ≫ f` is `f ∘ g`, and
`n • 𝟙 B` is the `n`-fold sum of the identity in the additive group of
endomorphisms of `B`, that is, multiplication by `n` on `B`. There is no
hypothesis on the characteristic of `k`, and `k` need not be perfect.

## Provenance

The statement is derived from Poincaré's complete reducibility theorem over
an arbitrary field, as follows.

Brian Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*,
L'Enseignement Mathématique 52 (2006), author preprint of June 17, 2006
(registered as `conrad-2006-chow-kk-image-trace-lang-neron`), §3,
Corollary 3.20 (PDF pp. 10–11): let `k` be a field; if `Y` is an abelian
subvariety of an abelian variety `X` over `k`, there is an abelian
subvariety `Z ⊆ X` such that the natural map `Y × Z → X` is an isogeny; in
particular, the isogeny category of abelian varieties over a field is
artinian and semisimple. Its proof reduces the case of an imperfect field
to the perfect closure, because over an imperfect field the underlying
reduced scheme of a group scheme can fail to be a subgroup scheme.

The isogeny category has the abelian varieties over `k` as objects and
`Hom(A, B) ⊗ ℚ` as morphisms. From the corollary:

1. `f` is an epimorphism of the isogeny category. Groups of homomorphisms
   of abelian varieties are torsion-free: if `m h₀ = 0` with `m > 0`, then
   `h₀` composed with multiplication by `m` is zero, and multiplication by
   `m` is an isogeny, hence surjective (Milne, *Abelian varieties*, 1986,
   author's revision of 2022, registered as
   `milne-abelian-varieties-1986-author-2022`, Theorem 8.2, PDF p. 13), so
   `h₀` is zero by the argument below. Now let `h ∈ Hom(B, C) ⊗ ℚ` with
   `h ∘ f = 0`, and choose a positive integer `m` with `m h = h₀ ⊗ 1` for
   some `h₀ ∈ Hom(B, C)`. Then `h₀ ∘ f` is zero in `Hom(A, C) ⊗ ℚ`, hence
   in the torsion-free group `Hom(A, C)`. The equalizer of `h₀` and `0` is
   a closed subscheme of `B` through which the surjective morphism `f`
   factors, so it contains every point of `B`; as `B` is reduced, it is
   `B`, so `h₀ = 0` and `h = 0`.
2. In a semisimple abelian category every epimorphism has a right inverse,
   so there is `γ ∈ Hom(B, A) ⊗ ℚ` with `f ∘ γ = 1`.
3. Writing `γ = g ⊗ (1/n)` with `g ∈ Hom(B, A)` and `n` a positive integer
   gives `f ∘ g = n` in `End(B)`, which is `g ≫ f = n • 𝟙 B`.

The translation to the Lean data:

- abelian varieties over `k` and their homomorphisms are the objects and
  morphisms of `AbelianScheme (Spec k)`, with the additive structure on
  homomorphisms inherited from the commutative group schemes
  (`Langlands/AbelianScheme/Basic.lean`);
- a surjective homomorphism of abelian varieties is one whose underlying
  morphism of schemes, `hom f`, is surjective.
