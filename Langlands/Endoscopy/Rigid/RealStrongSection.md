# `u(K)` for real `F` and a generating section of a canonical extension

This module studies Kaletha's profinite group `u = lim u_{E/F,n}` (here the Library's `U F K`
with its finite levels `LevelU i`) for a field `F` with an isomorphism `e : F ≃+* ℝ` and a
separable closure `K`. It then constructs the section of a canonical extension used in
Kaletha's Theorem 5.2 (T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math.
184 (2016), §5.2, pp. 595–596; source id `kaletha-rigid-inner-forms-2016`). Write `c` for
complex conjugation `ArchimedeanGalois.conj e`, so that `Γ = {1, c}`.

## The levels `(K/F, n)` and their coordinates

`Level.delta i t` is the map `Γ_{E/F} → Kˣ` that is `t` at `1` and `1` elsewhere.
`Level.delta_mem` shows that it lies in `R_{E/F}[n]` when `tⁿ = 1`.
`Level.transitionMaps_delta` computes its image under the transition maps: the fibre over `1`
contains `1`, and `Finset.prod_ite_eq'` collapses the product.

For `F ≅ ℝ` the group `Γ` is finite and discrete, so the trivial subgroup is open
(`RealU.botSubgroup`). `RealU.level e n` is the level `(K/F, n)`. Each level `i` lies below
`level e n` whenever `i.order ∣ n` (`RealU.le_level`). The quotient `Γ_{K/F}` has the two
elements `1` and `c` (`RealU.quot_cases`, `RealU.mk_conj_ne_one`).

- `RealU.eval e n : LevelU (level e n) →* Kˣ` sends the class of `f` to `f(1) f(c)⁻¹`. It kills
  the constant maps, and it is injective (`RealU.eval_injective`): if `f(1) = f(c)` then `f` is
  the constant map with value `f(1)`, an element of `μ_n`. Its values are `n`-th roots of unity
  (`RealU.eval_pow`).
- `RealU.coord e n = eval e n ∘ levelProj (level e n) : u(K) →* Kˣ` is the coordinate of `u(K)`
  at the level `(K/F, n)`. `RealU.coord_pow` gives `coord e n y ^ n = 1`, and
  `RealU.coord_pow_div` gives `coord e m y ^ (m / n) = coord e n y` for `n ∣ m`. For the second,
  the fibres of `Γ_{K/F} → Γ_{K/F}` are singletons, so the transition map raises values to the
  power `m / n` (`RealU.transitionMaps_level_apply`).
- `RealU.smul_eq_self`: `Γ` acts trivially on `u(K)`. This is the levelwise statement
  `smul_levelU_eq_self_of_real`.

## Elements from roots of unity and a topological generator

Let `ζ` be a family of roots of unity with `ζ(n)ⁿ = 1` and `ζ(m)^{m/n} = ζ(n)` for `n ∣ m`.
`RealU.ofRoots ζ` is the element of `u(K)` whose component at a level `i` is the class of
`Level.delta i (ζ i.order)`. Compatibility follows from `Level.transitionMaps_delta`.
`RealU.coord_ofRoots` shows `coord e n (ofRoots ζ) = ζ n`.

`RealU.root e n` is `exp(2πi/n)` transported to `K` by `complexEquiv e`. It is a primitive
`n`-th root of unity (`Complex.isPrimitiveRoot_exp`). The roots form a compatible family
(`RealU.root_pow_div`), and `RealU.generator e = ofRoots (root e)`.

Suppose `y : u(K)` has every coordinate `coord e n y` a primitive `n`-th root of unity.

- `RealU.exists_eq_pow_of_level`: every element of `LevelU (level e n)` is a power of the image
  of `y`. Its image under the injective `eval` is an `n`-th root of unity, hence a power of the
  primitive root `coord e n y`.
- `RealU.exists_levelProj_eq_pow`: the same holds at every level `i`, through
  `level e i.order`.
- `RealU.algebraicHom_ext`: two algebraic homomorphisms out of `u(K)` that agree at `y` are
  equal. Both factor through a common level `level e (i.order * j.order)`, where `y` generates.
- `RealU.orderOf_levelProj`: the image of `y` in `LevelU (level e n)` has order `n`.

## The generating section

`RealU.exists_generatingSection`: for a local invariant `inv` and a canonical extension `W`
(`W.IsCanonical inv`) there is a continuous section `s` of `W → Γ` with `s(1) = 1`, and a
`y : u(K)` with `W.incl y = s(c) s(c)`, such that every coordinate of `y` is a primitive root
of unity. Kaletha obtains this property from his explicit realization of `W` with the section
`σ ↦ 1 ⊠ σ`. The Lean proof works from the canonicity data alone.

1. From `W.IsCanonical inv`, take a continuous section `s₀` with factor set `ξ₀` whose
   level characters have the prescribed invariants. Put `x₀ = ξ₀(c, c) ξ₀(1, 1)`. Then
   `W.incl x₀ = s₀(c)²`.
2. `RealU.coord_two_eq_neg_one` gives `coord e 2 x₀ = -1`. At the level `(K/F, 2)` with `a = 1`
   (the index of the trivial subgroup is `2`, `RealU.index_level`), the level character
   `N_{K/F}` is `eval` (`RealU.levelCharacter_level_two`). The two-cocycle
   `σ, τ ↦ N_{K/F}(ξ₀(σ, τ))` has invariant `-1/2 ≠ 0` (`RealU.rationalClass_half_ne_zero`), so
   it is not a coboundary. By `isTwoCoboundary_iff_orderTwoValue` its value
   `orderTwoValue c = coord e 2 x₀` is therefore not `1`. Its square is `1`, so it is `-1`.
3. The generator also has `coord e 2 (generator e) = -1` (`RealU.coord_generator_two`). So
   `w = generator e · x₀⁻¹` has `coord e 2 w = 1`. Then `n ↦ coord e (2n) w` is a compatible
   family of `n`-th roots of unity, and `a = ofRoots (n ↦ coord e (2n) w)` satisfies
   `a² = w` coordinatewise.
4. Put `s(1) = 1` and `s(τ) = W.incl a · s₀(τ)` for `τ ≠ 1`. This is continuous because `Γ` is
   discrete. Since `Γ` acts trivially on `u(K)`, `W.incl a` commutes with `s₀(c)`, so
   `s(c)² = W.incl (a² x₀)`. Hence `coord e n (a² x₀) = coord e n (generator e) = root e n`,
   which is primitive.
