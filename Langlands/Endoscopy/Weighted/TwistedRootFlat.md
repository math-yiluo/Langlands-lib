# The real cocharacter space of a central torus of a Levi subgroup as a root flat

This module proves `Langlands.Endoscopy.Weighted.exists_rootFlat_eq_range`, the linear-algebra
step behind the last clause of `TwistedRootDatumStatement` (Waldspurger 2009, §2.1 and p. 137):
the space `𝔞_M̃` is a flat of the relative root arrangement of a torus `A₀`, i.e. the common
kernel of the relative roots that vanish at one of its points.

## Statement

Let `F` be a field, `m : M ⟶ G` a homomorphism of affine group schemes over `F` that is a
monomorphism (`Mono m.hom.hom`), with `M` smooth and connected. Let `A₀` and `A` be split tori,
`a : A₀ → M` a homomorphism with finitely many relative roots of `i := a ≫ m` in `G`, and
`f : A ⟶ A₀` a homomorphism of commutative group schemes such that

* `f ≫ a` is central in `M` (`IsCentral`), and
* every cocharacter `ν` of `A₀` for which `ν ≫ a` is central in `M` has a positive multiple
  `n • ν` of the form `w ≫ f` for a cocharacter `w` of `A`.

Then some `h₀ ∈ V A₀ = ℝ ⊗ X_*(A₀)` satisfies
`LinearMap.range (cocharacterMapReal f) = rootFlat (a ≫ m) h₀`, where `rootFlat i h₀` is the
common kernel in `V A₀` of the relative roots of `i` vanishing at `h₀`.

Only `[Field F]` is needed; `rootFlat` itself uses no further structure of `F`.

## Proof

Write `p` for the range of `cocharacterMapReal f`.

1. *Choice of `h₀`.* The relative roots `α` of `i` whose evaluation `eval A₀ α` is not
   identically zero on `p` form a finite family of linear forms, each nonzero on `p`. By
   `Module.Dual.exists_forall_mem_ne_zero_of_forall_exists` (a real vector space is not a finite
   union of proper subspaces) there is `h₀ ∈ p` at which none of them vanishes. Hence a relative
   root vanishing at `h₀` vanishes on all of `p`.
2. *`p ≤ rootFlat i h₀`* is then immediate from the definition (`mem_rootAnnihilator`).
3. *`rootFlat i h₀ ≤ p`.* The set `J` of relative roots vanishing at `h₀` is finite, so by
   `rootAnnihilator_le_iff_integral` it suffices to show `1 ⊗ ν ∈ p` for every integral
   cocharacter `ν` of `A₀` with `⟨α, ν⟩ = 0` for all `α ∈ J`.
   * Every relative root `β` of `a` (weights of `A₀` on the Lie algebra of `M`) is a relative
     root of `a ≫ m` (`roots_subset_comp`, using that `m` is a monomorphism), and
     `f ≫ β = 0` because `f ≫ a` is central in `M` (`root_restrict_eq_zero_of_isCentral`).
     So `β` vanishes on `p`, in particular at `h₀`, and `β ∈ J`.
   * Hence `ν` annihilates every relative root of `a`, and `ν ≫ a` is central in `M` by
     `rootAnnihilatorCentrality` (here `M` smooth, affine and connected is used).
   * By the hypothesis on `f`, `n • ν = w ≫ f` for some `n > 0`, so `n • (1 ⊗ ν) ∈ p` and,
     dividing by `n` in the real vector space, `1 ⊗ ν ∈ p`.

## Use

For the twisted Levi `M̃` the torus `A` is `A_M̃` and `f` its map to the torus `A₀` of a
minimal twisted Levi subgroup inside `M`; the second hypothesis says that the central
cocharacters of `M` in `A₀` lie rationally in `X_*(A_M̃)`, which holds when `A₀` is the
connected fixed part of a maximal split torus of `M` under an automorphism agreeing with `δ`
on the centre of `M`.
