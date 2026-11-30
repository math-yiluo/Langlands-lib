# The derived E₆ Levi and its complementary A₂ subgroup over a split pinning

This module proves the two group-theoretic facts behind the construction in Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed pp. 383–384. There `G`
is simply connected of type E₆, `C` is the centralizer of a cocharacter, `H = [C, C]` has type
`A₂ × A₂`, and `B = Z_G(H)` (read as its identity component) is simply connected of type `A₂`.
The facts are that `H` and `B` commute and that `C ⊆ HB`. Here both are proved over a split
pinning, in the form needed for descent.

## Setting

Throughout, `p : SplitPinning G` is a split pinning of `G` with simple roots numbered by
`e : p.base.support ≃ Fin 6`. The Cartan matrix is `CartanMatrix.E 6` (hypothesis `hE`), and
`G` is simply connected. The cocharacter `ν` of the pinned torus pairs to `m > 0` with the
simple roots numbered `1` and `3` (the set `shortArmAndCenter`, Bourbaki's `α₂` and `α₄`) and
to `0` with the others. Further:

- `j : M ⟶ G` represents the dynamic centralizer of `ν`, and `i : D ⟶ M` is the derived
  subgroup of `M`;
- `R : StandardLeviDerivedPinning p ν j i` is a split pinning of `D` on the zero face of `ν`;
- `c : C ⟶ G`, `l : A ⟶ C` and `Q : TypeE6ComplementaryLeviPinning p e c l` give a split
  pinning of `A` of type A₂. Its torus maps to the pinned torus of `G` (`Q.torusMap`), and
  its two coweights `Q.shortArmCoweight` and `Q.centerCoweight` span its cocharacters. Their
  images pair with the simple roots of `G` as the fundamental coweights at `1` and `3`.

## Statements

- `SplitPinning.commute_derivedLevi_complementaryLevi`: over an algebraically closed field,
  suppose that the root correspondence of `R.face` is restriction along `R.torusMap` and that
  `c` represents the centralizer of the pinned torus of `D`. Suppose also that `l` is the derived
  subgroup of `C` and `A` is simply connected. Then for every test scheme `U` and points `x` of
  `D` and `y` of `A`, the images of `x` and `y` in `G` commute.
- `SplitPinning.range_le_of_derivedLevi_complementaryLevi`: over any field, let `i' : D' ⟶ G`
  be a closed subgroup containing the images of `D` and of `A`. Then it contains the image of
  `M`.

## Proof of the commutation

By `IsSemisimple.commute_of_rootSubgroups_commute`, it is enough to show that the images of the
root subgroups of `D` and of `A` commute. These root subgroups are taken for the pinned tori
`S₁` of `D` and `S₂` of `A`. Map the product torus `S₁ × S₂` to the pinned torus of `G` by
`(s₁, s₂) ↦ R.torusMap s₁ · Q.torusMap s₂`. The two root subgroups are root subgroups of
`S₁ × S₂` for roots `α` and `β` supported on the first and second factor. Each also lies in
the fixed points of the other factor:

- `M` centralizes the image of `S₂`. Every root of `G` on which `ν` vanishes vanishes on the
  image of every cocharacter of `S₂` (the private lemma `root'_complementary_eq_zero`). The
  root is in the span of the simple roots on which `ν` vanishes, and these pair to zero with
  the two spanning coweights of `Q`. The private lemma
  `dynamicCentralizer_le_torusCentralizer_of_pairings` then compares dynamic and torus
  centralizers through `centralizingCocharacter` and `dynamicCentralizer_le_of_root_zero_imp`.
- `A` lies in `C`, which centralizes the pinned torus of `D` by hypothesis.

By `RelativeRoot.commute_of_prod_no_strict_combinations`, it remains to show that no
combination `n • α + n' • β` with `n, n' > 0` is a root of the product torus. Such a root comes
from a root `r` of `G`. The restriction of `r` to the image of `S₁` is `n` times the
restriction of a root `r₁` of `G` with `⟨r₁, ν⟩ = 0`. The long-arm simple coroots come from
`S₁`, so `⟨r, α∨⟩ = n ⟨r₁, α∨⟩` for each of them. By
`root'_eq_zero_of_longArm_pairing_multiple` (the finite E₆ check in
`Langlands.LinearAlgebra.CartanE6LongArmFaceMultiples`), `⟨r, ν⟩ = 0`. So `r` vanishes on the
image of `S₂`. Then `n' • β = 0`, by `RelativeRoot.eq_zero_of_latticePairing_eq_zero`, which
contradicts `β ≠ 0`.

## Proof of the containment

Let `L` be the cocharacters of the pinned torus of `G` that land in `D'`
(`cocharactersLandingIn`). Let `αᵢ∨` be the coroot of the simple root numbered `i`, and `ω₁`,
`ω₃` the images of `Q.shortArmCoweight` and `Q.centerCoweight`.

- The long-arm coroots `α₀∨, α₂∨, α₄∨, α₅∨` lie in the image of the cocharacters of `D`
  (`StandardLeviDerivedPinning.range_cocharacterMapInt_eq_span_simple`), so they lie in `L`.
- `ω₁` and `ω₃` lie in `L` through `A`.
- A cocharacter of the simply connected group `G` is determined by its pairings with the simple
  roots (`Langlands.RootDatum.Triangular.eq_zero_of_forall_simple_coroot` and
  `splitSimplyConnectedCorootSpan`). The pairings, checked by `decide`, give
  `α₁∨ = 2 • ω₁ - ω₃` and
  `3 • α₃∨ = ω₁ - α₀∨ - 2 • α₁∨ - 2 • α₂∨ - 2 • α₄∨ - α₅∨`.
  Hence `α₁∨ ∈ L`, and `α₃∨ ∈ L` because `L` is saturated
  (`mem_cocharactersLandingIn_of_zsmul_mem`).

The simple coroots span all cocharacters of `G` (`RootPairing.Base.span_coroot_support` and
`splitSimplyConnectedCorootSpan`), so `L` is everything. By
`IsSplitTorus.range_le_of_cocharacters`, the pinned torus lies in `D'`.

`M` is connected reductive (`dynamicCentralizerReductive`). So it is the product of a central
torus `Z` and its derived subgroup, in the sense that the multiplication map is an epimorphism
(`reductiveCentralDerivedProduct`). The pinned torus factors through `M` as a maximal torus
`t`, and its centralizer in `M` is its image (`maximalTorusCentralizer`). So the central `Z`
lies in the image of `t` (`IsCentral.range_le_torusCentralizer`), and hence in the inverse
image of `D'`. The derived subgroup of `M` is the image of `D`, which lies in `D'` by
hypothesis. The inverse image of `D'` in `M` has the closed representative
`subgroupIntersectionFst j i'`. Since it contains both factors, it is all of `M`
(`SubgroupFunctor.eq_top_of_hasClosedRepresentative_of_epi_subgroupProductMap`).
