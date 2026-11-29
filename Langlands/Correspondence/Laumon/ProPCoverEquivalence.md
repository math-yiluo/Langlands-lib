# Covers with `p`-group monodromy and maximal pro-`p` quotients

Let `f : X ⟶ Y` be a morphism of schemes, `x : Spec Ω → X` a geometric point and
`ψ = pullbackPathHom f x : π₁(X, x) → π₁(Y, f ∘ x)`, where `π₁(X, x) = Aut (fiber x)`. This
module derives the statements on covers in Katz (1986), Proposition (1.4.2), p. 79, from the
behaviour of `ψ` on maximal pro-`p` quotients. Katz deduces the equivalence of categories from
the isomorphism of maximal pro-`p` quotients; the module carries out that deduction with
Mathlib's Galois theory of fibre functors.

## Monodromy

- `isPGroup_range_toPermHom_iff`: the image of a group `G` in the permutations of a `G`-set `S`
  is a `p`-group if and only if every `g` has a power `g ^ p ^ k` acting trivially on `S`. This is
  the elementwise form of `HasPGroupMonodromy` used below.
- `smul_eq_of_mk_eq`: let `E` have `p`-group monodromy at `t`. Two elements of `π₁(Y, t)` with the
  same image in the maximal pro-`p` quotient act in the same way on the fibre of `E`. This
  follows from `smul_eq_of_mem_maximalProPKernel` of
  `Langlands.Correspondence.Laumon.MaximalProPQuotientMap`.

## Pullback and fibres

weil-conjectures's `pullbackFiberIso f x` identifies the fibre at `x` of `f^* P` with the fibre at
`f ∘ x` of `P`, naturally in `P`.

- `pullbackFiberIso_inv_app_hom_app`, `pullbackFiberIso_hom_app_inv_app` and
  `pullbackFiberIso_hom_app_injective` are its elementwise inverse laws.
- `fiber_map_pullbackFiberIso_hom_app` is its naturality, elementwise.
- `pullbackPathHom_smul`: it intertwines the action of `σ ∈ π₁(X, x)` with that of `ψ σ`. This
  holds by the definition of `pullbackPathHom` through `pullbackPathIso`.
- `hasPGroupMonodromy_pullback`: if `E` has `p`-group monodromy at `f ∘ x`, then `f^* E` has
  `p`-group monodromy at `x`. If `ψ σ ^ p ^ k` acts trivially on the fibre of `E`, then
  `σ ^ p ^ k` acts trivially on the fibre of `f^* E`.

## Full faithfulness

`bijective_pullback_map` assumes `X` and `Y` connected and
`maximalProPQuotientMap p ψ _ : π₁(X, x)(p) → π₁(Y, f ∘ x)(p)` surjective. For covers `E`, `E'`
of `Y` with `p`-group monodromy at `f ∘ x`, `φ ↦ f^* φ` is then a bijection from `E ⟶ E'` to
`f^* E ⟶ f^* E'`.

- Injectivity: the fibre functor at `f ∘ x` is faithful. By naturality of `pullbackFiberIso`, its
  value on `φ` is determined by the fibre map of `f^* φ` at `x`.
- Surjectivity: for `g : f^* E ⟶ f^* E'`, transport the fibre map of `g` at `x` along
  `pullbackFiberIso` to a map `h` between the fibres of `E` and `E'` at `f ∘ x`. Let
  `b ∈ π₁(Y, f ∘ x)`. By surjectivity on maximal pro-`p` quotients, `b` and some `ψ σ` have the
  same image in `π₁(Y, f ∘ x)(p)`. Then `b` acts on both fibres as `ψ σ` does
  (`smul_eq_of_mk_eq`). Since the fibre map of `g` commutes with `σ`, `h` commutes with `b`. So
  `h` is a morphism of `π₁(Y, f ∘ x)`-sets. Mathlib's `functorToAction F` is full for a fibre
  functor `F` of a Galois category, and weil-conjectures makes `fiber (x ≫ f)` a fibre functor
  since `Y` is connected. So `h` is the fibre map of some `φ : E ⟶ E'`. Faithfulness of the fibre functor at `x` gives
  `f^* φ = g`.

## Essential surjectivity

`exists_pullback_iso` assumes `X` and `Y` connected and `maximalProPQuotientMap p ψ _`
bijective. Every cover `D` of `X` with `p`-group monodromy at `x` is then isomorphic to `f^* E`
for a cover `E` of `Y` with `p`-group monodromy at `f ∘ x`.

1. The quotient `π₁(Y, f ∘ x)(p)` is Hausdorff, its kernel being closed
   (`isClosed_maximalProPKernel`). The source `π₁(X, x)(p)` is compact, so the continuous
   bijection is an isomorphism `Φ` of topological groups (`Continuous.homeoOfEquivCompactToT2`).
2. By `p`-group monodromy, the action of `π₁(X, x)` on the fibre `S` of `D` factors through
   `π₁(X, x)(p)`: `QuotientGroup.lift` together with `maximalProPKernel_le_ker_toPermHom`. The
   quotient map is open, so this action is continuous.
3. Restricting along `π₁(Y, f ∘ x) → π₁(Y, f ∘ x)(p)` composed with `Φ⁻¹` gives a finite
   continuous `π₁(Y, f ∘ x)`-set `T` with underlying set `S` (`ContAction.res`). Mathlib's
   `functorToContAction` of a fibre functor is essentially surjective, so `T` is the fibre at
   `f ∘ x` of a cover `E`, by an equivariant bijection `k`.
4. `E` has `p`-group monodromy. For `b ∈ π₁(Y, f ∘ x)` choose `σ ∈ π₁(X, x)` with class
   `Φ⁻¹(b)`. A power `σ ^ p ^ n` acts trivially on `S`, hence so does `b ^ p ^ n` on the fibre
   of `E`, through `k`.
5. `pullbackFiberIso` followed by `k` is a bijection from the fibre of `f^* E` at `x` to `S`.
   It is `π₁(X, x)`-equivariant: by `pullbackPathHom_smul`, `σ` acts through `ψ σ`. By
   construction, `ψ σ` acts on `T` through `Φ⁻¹(Φ(class of σ))`, which is the class of `σ`.
   Mathlib's `functorToAction` is full and faithful, so this equivariant bijection is the fibre
   of an isomorphism `f^* E ≅ D` (`Functor.preimageIso`).
