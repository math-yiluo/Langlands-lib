# Quasi-inverses of isogenies and quasi-sections from finite kernels

Lean module: `Langlands.AbelianScheme.SurjectiveHomQuasiSectionReduction`, namespace
`Langlands.AbelianScheme`.

The module proves two facts about abelian varieties over a field `k`, meaning abelian
schemes over `Spec k`. Composition is diagrammatic, so `ψ ≫ l` is `l ∘ ψ`.

## Declarations

- `exists_quasiInverse_of_isIsogeny l hl`: if `l : A ⟶ A'` is a homomorphism whose
  underlying group-scheme homomorphism is an isogeny (finite, flat and surjective), there
  are `ψ : A' ⟶ A` and `n : ℕ` with `0 < n`, `ψ ≫ l = n • 𝟙 A'` and `l ≫ ψ = n • 𝟙 A`.

  Proof. The scheme kernel `K` of `l` is finite and flat over the field, as a base change
  of `l` along the unit section (`GroupScheme.kernel_isPullback_scheme`). By
  `GroupScheme.exists_pow_eq_one_of_isFinite_of_flat`, some `N > 0` kills every point of
  `K`, so multiplication by `N` on `K` is trivial. The Library's isogeny descent
  `GroupScheme.descent` then factors multiplication by `N` on `A'` through `l`. The
  equations `GroupScheme.descent_comp` and `GroupScheme.comp_descent` give both
  identities, since `n • 𝟙` is multiplication by `n`.

- `exists_comp_eq_nsmul_of_isFinite_kernel f g hfin`: let `f : A ⟶ B` and `g : B ⟶ A`. If
  the scheme kernel of `g ≫ f` is finite over the field, there are `h : B ⟶ A` and
  `n : ℕ` with `0 < n` and `h ≫ f = n • 𝟙 B`.

  Proof. The endomorphism `g ≫ f` of `B` has finite kernel, so it is an isogeny by
  `GroupScheme.fieldFiniteKernelIsogeny`. The first lemma gives `d` and `N > 0` with
  `d ≫ (g ≫ f) = N • 𝟙 B`, and `h := d ≫ g` works.

## Provenance

These are standard facts about isogenies, from J. S. Milne, *Abelian Varieties* (1986,
author revision of January 2, 2022, registered as
`milne-abelian-varieties-1986-author-2022`), §8, PDF p. 12. The paragraph after
Proposition 8.1 notes that if `n` is the degree of an isogeny `f : A → B`, then
`Ker(f) ⊆ Ker(n_A)`, so `n_A = g ∘ f` for an isogeny `g : B → A`. The first lemma asserts
such a factorization together with `f ∘ g = n_B`; its proof uses a positive integer that
kills the kernel in place of the degree. The second combines it with Proposition 8.1, (c) ⇒ (a), for an endomorphism:
an endomorphism of an abelian variety with finite kernel is an isogeny.
