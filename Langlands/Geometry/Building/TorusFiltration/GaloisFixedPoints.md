# Rational representatives of fixed classes of the minimal congruent filtration

The fixed-representative theorem supplies the point half of the descent
step at the end of the proof of KP
Theorem 13.5.1 (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023,
printed p. 476), for tori. KP argue there that `H¹(Gal(K/k), G(K)_{x,s}) = 0`
implies that every `Gal(K/k)`-fixed class of `G(K)_{x,r} / G(K)_{x,s}` has a
rational representative. The module proves this argument once for abstract
groups and then for the minimal congruent filtration `T(K)_r` of a torus.

## Generic statement

`exists_mem_mul_fixed_of_subsingleton_cohomology`. Let `Γ` be a topological
group acting on a commutative group `M` by `act : Γ → M →* M`. Let `A` and `B`
be subgroups of `M` such that the action restricts to monoid homomorphisms
`αA : Γ →* Monoid.End A` and `αB : Γ →* Monoid.End B` (the hypotheses `hαA` and
`hαB` say that `αA σ x` and `αB σ x` are `act σ x`). Assume that both
restrictions are smooth as discrete modules (`IsSmoothRep` of the associated
representations) and that the continuous cohomology `H¹(Γ, B)` is trivial. If
`g ∈ A` and `g⁻¹ · act σ g ∈ B` for every `σ`, then `g · h` is fixed by every
`act σ` for some `h ∈ B`.

The map `f(σ) = g⁻¹ · σ(g)` is a crossed homomorphism `Γ → B`. The identity
`f(στ) = f(σ) · σ(f(τ))` follows from the composition law of `act` on `A`. It
is locally constant because it factors through the orbit map `σ ↦ σ(g)` of the smooth
module `A`, which is locally constant. The vanishing of `H¹` gives, through
`exists_eq_sub_of_crossedHom` (module
`Langlands.Cohomology.Profinite.CrossedHomomorphisms`), an `a ∈ B` with
`f(σ) = σ(a) / a` for every `σ`. Taking `h = a⁻¹` gives
`σ(g a⁻¹) = g · f(σ) · σ(a)⁻¹ = g a⁻¹`.

## Tori over `F^ur`

Let `F` be a nonarchimedean local field, `K = F^ur` (`inertiaFixedField F`), `T`
a torus over `F` and `T_K = torusUnramifiedBaseChange F T`. The module defines

- `torusUnramifiedConjugate F T σ`, the action of `σ ∈ Aut(K/F)` on the
  rational points of `T_K`, as a group endomorphism (it is
  `rationalConjugate F K T σ`);
- `torusUnramifiedExtend F T`, extension of scalars `T(F) → T(K)` with values in
  the rational points of `T_K` (it is `rationalExtend F K T`);

with the `rfl` lemmas `torusUnramifiedConjugate_apply` and
`torusUnramifiedExtend_apply`.

`exists_mem_minimalCongruentPoints_mul_mem_range` assumes
`MinimalCongruentCohomologyStatement` (corrected KP Corollary B.10.14, module
`Langlands.Geometry.Building.TorusFiltration.GaloisStatements`) as a hypothesis.
Let `0 < s` and `g ∈ T(K)_r` (`minimalCongruentPoints` of `T_K`) with
`g⁻¹ · σ(g) ∈ T(K)_s` for every `σ`. Then `g · h` is the extension of a point of
`T(F)` for some `h ∈ T(K)_s`.

The cohomology statement at depth `s > 0` gives the `Γ`-stability of
`T(K)_s` and the vanishing of its `H¹`. `minimalCongruentGaloisStable` and
`minimalCongruentGaloisModule_isSmooth` give the stability and smoothness of
`T(K)_r` and `T(K)_s`. The generic statement then makes `g · h` fixed by every
`σ`. A fixed point of `T(K)` is rational by
`exists_rationalExtend_eq_of_fixed_of_isGalois`.
