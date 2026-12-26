# Tame root values at special positions: proof

Module `Langlands.Endoscopy.Weighted.FacetSpecialTameProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.SpecialTameStatement` (stated in
`Langlands.Endoscopy.Weighted.FacetHeightLawInputs`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.specialTameStatement`. Let `C : Chart R P` realize a
transport `t`, let `v₀` be a position of `t` that is special for `C` (`C.Special v₀`), and
assume `WaldspurgerGood N p` with `p = ringChar k` and `rank D.X ≤ N`. Then for every root
`a : R` the denominator of `v₀(root a)` is not divisible by `p`.

The hypothesis `C.NormalizedBy W` of the statement is not used by the proof.

The auxiliary lemmas live in the namespace
`Langlands.Endoscopy.Weighted.Facet.SpecialTame`. Throughout, `K = SeparableClosure F`.

## Tame rationals

- `Tame p q` says that `q * e` is an integer for some natural number `e` not divisible by
  `p`.
- `tame_intCast`, `tame_zero`: integers are tame.
- `Tame.add`, `Tame.neg`, `Tame.sub`, `Tame.sum`: for a prime `p`, tame rationals form an
  additive group (multiply the two denominators, which stay prime to `p`).
- `Tame.natCast_mul`: `n * q` is tame when `q` is.
- `Tame.of_natCast_mul`: if `k * q` is tame and `p ∤ k`, then `q` is tame.
- `Tame.not_dvd_den`: a tame rational has denominator prime to `p`; this is the form of
  the conclusion of `SpecialTameStatement`.

## Linear algebra of the averaged position

- `exists_int_multiple`: for a `ℚ`-valued `ℤ`-linear form `u` on a finite free
  `ℤ`-module there are `M > 0` and an integral linear form `w` with `w = M • u`. Here
  `M` is the product of the denominators of the values of `u` on a basis
  (`Module.finBasis`).
- `exists_average`: let `v` be a position of `t`, let `H` be a finite subgroup of
  `Aut(D.X)` equal to the range of `t.weight`, and assume every shift `t.shift τ a` is
  tame. Then `u = ∑_{h ∈ H} v ∘ h` is invariant under every `t.weight τ`, and
  `|H| · v(root a) − u(root a)` is tame for every root `a`. Indeed, for `h = t.weight τ`,
  the transport identity `t.root` and the position equation give
  `v(h(root a)) = v(root a) − t.shift τ a`, so the difference is a sum of shifts.

## Chart coordinates of weight vectors

- `expand_symm_extend`: `C.expand.symm` of the base change of a rational Lie vector `X` to
  `K` is the pair formed by the toral coordinates and the root coordinates of `X` given by
  the tame coordinate map `f : C.Coordinates` (this is `f.spec`).
- `smul_eq_basePointAdjoint`: the action `g • X` of a rational point on the rational Lie
  algebra is `basePointAdjoint g X`.
- `weight_coords`: let `a : T → C.G` be a maximal split torus whose geometric points lie in
  the chart torus, and `X` a vector in the weight space of a character `β` of `T`. For a
  cocharacter `ν` of `T`, `X` lies in the weight space of `ν ≫ a` for the integer
  `⟨β, ν⟩` (`weightSpace_le_comp`, `Gm.powerHom_gmEndEquiv`). Since `ν ≫ a` lies in the
  chart apartment (`Chart.inApartment_restrict`), its weight support lemma shows: if
  `⟨β, ν⟩ ≠ 0` the toral coordinates of `X` vanish, and a root `c` with nonzero
  coordinate satisfies `⟨C.restrict (root c), ν⟩ = ⟨β, ν⟩`.
- `exists_depth`: if `X ≠ 0` has zero toral coordinates, then some root `c` has a nonzero
  coordinate of valuation `q` such that for every `d`, `X` lies in the lattice
  `f.lattice v d` exactly when `d ≤ q + v(root c)`. The root `c` minimizes
  `val(coordinate) + v(root c)` over the nonempty support of the root coordinates; the
  support is nonempty because the base change to `K` is injective
  (`Lie.lieKernelMapLinear_base_injective`). The equivalence is the description of the
  lattice in `Coordinates.mem_lattice`.

## Relative roots at a special position

`tame_relativeRoot`: assume `p` is an odd prime, `a : T → C.G` is a maximal split torus with
geometric points in the chart torus such that every element `n` of the normalizer of its
rational points conjugates them like some `g` fixing `v` (the clause of `Chart.Special`),
all finite valuations of root coordinates are tame, `L · v(root c) − u(root c)` is tame for
all roots `c`, and `M · u(χ) = ⟨C.restrict χ, ν₀⟩` for a cocharacter `ν₀` of `T` and some
`M > 0`. Then `⟨α, ν₀⟩ / M` is tame for every relative root `α` of `a`.

Proof as implemented:

1. The relative root system of `a` (`relativeRootSystem`) gives a relative reflection
   for `α` (`HasRelativeRootSystem.exists_isRelativeReflection`), represented by an
   element `n` of the normalizer points of `a`, with `weylAction a n α = −α`
   (`IsRelativeReflection.weylAction_apply_self`).
2. Over the infinite field `F`, the normalizer and centralizer points of `a` are the
   group-theoretic normalizer and centralizer of its rational points
   (`normalizerPointsInfiniteField`). The special hypothesis gives `g` fixing `v` with the
   same conjugation action as `n`, so `n⁻¹ g` centralizes the torus, `g` is a normalizer
   point, and `weylAction a g = weylAction a n`
   (`weylAction_eq_one_of_mem_centralizerPoints`); hence `weylAction a g α = −α`.
3. Pick `X ≠ 0` in the weight space of `α`. By `map_weightSpace_weylAction`, `g • X` is a
   nonzero vector of weight `−α`.
4. Since `α ≠ 0`, some cocharacter `ν₁` has `⟨α, ν₁⟩ ≠ 0`
   (`RelativeRoot.eq_zero_of_latticePairing_eq_zero`), so by `weight_coords` both `X` and
   `g • X` have zero toral coordinates. `exists_depth` gives roots `c, c'` and valuations
   `q, q'` with depths `q + v(root c)` for `X` and `q' + v(root c')` for `g • X`.
5. As `g` fixes `v`, it preserves every lattice `f.lattice v d`
   (`Coordinates.smul_mem_lattice`), so the two depths are equal.
6. By `weight_coords` with `ν₀`, `u(root c) = ⟨α, ν₀⟩ / M` and
   `u(root c') = −⟨α, ν₀⟩ / M`. Multiplying the depths by `L` and using the tameness of
   `q`, `q'` and of `L · v(root c) − u(root c)`, both
   `L · depth − ⟨α, ν₀⟩ / M` and `L · depth + ⟨α, ν₀⟩ / M` are tame; their difference
   `2 ⟨α, ν₀⟩ / M` is tame, and since `p ≠ 2` so is `⟨α, ν₀⟩ / M`.

## The theorem

`specialTameStatement`:

- If `p = 2`, then `WaldspurgerGood N 2` forces `N = 0`, so `D.X` has rank zero, every
  root is `0`, and `v₀(root a) = 0` has denominator `1`.
- Otherwise, `coordinatesStatement` gives a tame coordinate map `f`, and
  `denominatorStatement` shows that the shifts and the finite valuations of root
  coordinates are tame. `weightImageStatement` gives the finite subgroup `H` equal to the
  range of `t.weight`; its order is prime to `p` by `not_dvd_card_of_lattice` and the rank
  bound in `WaldspurgerGood`.
- `exists_average` gives the invariant form `u` and `exists_int_multiple` gives an integral
  invariant form `w = M • u`. `Chart.Realizes.exists_inApartment` turns `w` into a
  cocharacter of the chart torus in the chart apartment, and
  `Chart.InApartment.exists_cocharacter` (with `latticeCopairing_apply`) writes it as the
  pairing of restricted characters with a cocharacter `ν₀` of the maximal split torus `T`
  supplied by `C.Special v₀`.
- For a root `a`, `u(root a) = ⟨C.restrict (root a), ν₀⟩ / M`. If the restriction is
  zero this is `0`; otherwise it is a relative root (`Chart.mem_relativeRoots_iff`) and
  `tame_relativeRoot` (with `L = |H|`) makes it tame. Then
  `|H| · v₀(root a) = (|H| · v₀(root a) − u(root a)) + u(root a)` is tame, so
  `v₀(root a)` is tame because `p ∤ |H|` (`Tame.of_natCast_mul`), and `Tame.not_dvd_den`
  concludes.
