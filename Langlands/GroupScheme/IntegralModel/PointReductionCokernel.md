# The integral-point quotient of a model morphism and a special-fibre cokernel

## Setting

Let `R` be a domain with fraction field `K` (`IsFractionRing R K`), let `G`
be a group scheme over `Spec K`, and let `M N : IntegralModel R K G` be two
supplied integral models. The module `Langlands.GroupScheme.IntegralModel`
gives the integral sections `M.integralSections = M.group(R)`, the
homomorphism `M.integralPointMap` into the generic rational points
`rationalPoints G = G(K)`, and its range `M.integralPoints`. The module
`Langlands.GroupScheme.IntegralModel.HenselianReduction` proves that
`M.integralPointMap` is injective (`integralPointMap_injective`). So
`MonoidHom.ofInjective M.integralPointMap_injective` is a group isomorphism
from `M.integralSections` onto `M.integralPoints`.

From `pointMapToSpecialFibreQuotient` on, `R` is local with residue field
`𝔣 = IsLocalRing.ResidueField R`. The module
`Langlands.GroupScheme.IntegralModelReduction` gives the special fibre
`M.specialFibre = M_𝔣`, the reduction homomorphism
`M.reduction : M.integralSections →* M_𝔣(𝔣)`, the first congruence subgroup
`M.congruenceSubgroup ⊆ G(K)` (the image of the kernel of reduction), and
the special-fibre map `f.specialFibreMap : N_𝔣 ⟶ M_𝔣` of a model morphism
`f`. Fix a group scheme `Q` over `Spec 𝔣` and a homomorphism
`q : M.specialFibre ⟶ Q`, with map `rationalPoints.map q : M_𝔣(𝔣) → Q(𝔣)` on
residue points. The remaining declarations assume `[HenselianLocalRing R]`
and a morphism `f : N.Hom M (𝟙 G)`: a morphism `N.group ⟶ M.group` whose
generic fibre, read through the two supplied generic identifications, is the
identity of `G`.

## Declarations

- `pointMapToSpecialFibreQuotient q : M.integralPoints →* rationalPoints Q`
  sends an integral point to its unique integral section, reduces that
  section to `M_𝔣(𝔣)` and applies `rationalPoints.map q`.
  `pointMapToSpecialFibreQuotient_apply` states that the image of the integral
  point of a section `x` is `rationalPoints.map q (M.reduction x)`.
- `pointMapToSpecialFibreQuotient_surjective q hM hq`: if `M` is smooth and
  `hq : Function.Surjective (rationalPoints.map q)`, the map is surjective.
  The Library's `reduction_surjective` (Henselian base, smooth model) makes
  reduction surjective.
- `Hom.ker_pointMapToSpecialFibreQuotient f q hN hC hK` assumes that `N` is
  smooth, that `hC : M.congruenceSubgroup ≤ N.integralPoints`, and that
  `hK : (rationalPoints.map q).ker = (rationalPoints.map f.specialFibreMap).range`.
  It states that the kernel of the map is
  `N.integralPoints.subgroupOf M.integralPoints`. Let `X` be the section of
  an integral point of `M` whose reduction lies in the kernel of `q`. By `hK`
  this reduction is the image of a residue point of `N_𝔣`. By
  `reduction_surjective` for the smooth model `N`, that residue point is the
  reduction of a section `y` of `N`. Naturality of reduction
  (`Hom.reduction_naturality`) shows that `X` and the section `Y` of `M`
  obtained from `y` by `f` have the same reduction. So `X Y⁻¹` lies in the
  kernel of reduction, and its integral point lies in the first congruence
  subgroup of `M`, hence in `N.integralPoints` by `hC`. The integral point of
  `Y` is that of `y` (`Hom.integralPointMap_naturality` for the identity of
  `G`). The integral point of `X` is the product of these two points of
  `N.integralPoints`. Conversely, if the integral point of `X` is that of a
  section `y` of `N`, injectivity of `M.integralPointMap` shows that `X` is
  obtained from `y` by `f`. Naturality of reduction then puts the reduction of
  `X` in the image of `N_𝔣(𝔣)`, which is the kernel of `q` by `hK`.
- `Hom.integralPoints_subgroupOf_normal f q hN hC hK`: under the same
  hypotheses, `N.integralPoints.subgroupOf M.integralPoints` is a normal
  subgroup of `M.integralPoints`, being the kernel of a homomorphism.
- `pointQuotientEquivSpecialFibreCokernel f q hN hM hC hq hK` takes these
  hypotheses for smooth `N` and `M` and gives a group isomorphism

  ```text
  M.integralPoints ⧸ N.integralPoints.subgroupOf M.integralPoints ≃* rationalPoints Q.
  ```

  The subgroup `N.integralPoints.subgroupOf M.integralPoints` consists of
  the integral points of `M` that are integral points of `N`. Every integral
  point of `N` is an integral point of `M` (`Hom.map_mem_integralPoints`,
  with the identity of `G` as generic map). So this subgroup is the group of
  integral points of `N`, regarded inside that of `M`. The quotient group
  needs the instance argument
  `[(N.integralPoints.subgroupOf M.integralPoints).Normal]`, which
  `Hom.integralPoints_subgroupOf_normal` supplies. Normality is a
  proposition, so the isomorphism does not depend on the proof supplied. The
  construction is the first isomorphism theorem
  (`QuotientGroup.quotientKerEquivOfSurjective`) for
  `pointMapToSpecialFibreQuotient q`, combined with the kernel computation
  via `QuotientGroup.quotientMulEquivOfEq`.
- `pointQuotientEquivSpecialFibreCokernel_mk`: the isomorphism sends the class
  of the integral point of a section `x` of `M` to
  `rationalPoints.map q (M.reduction x)`.

## Relation to the literature

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.10.17 (printed p. 695; PDF p. 726), concerns the smooth models `𝒯_r` of the
minimal congruent filtration of a torus with `0 < r < s ≤ r + 1`. Its proof
begins by identifying the quotient of the filtration groups with
`𝒯_r(𝒪)/𝒯_s(𝒪)` and then with `cok(𝒯̄_s → 𝒯̄_r)(𝔣̄)`, where `𝒯̄` denotes the
special fibre. The second identification is the isomorphism of this module
for `M = 𝒯_r` and `N = 𝒯_s`. The hypotheses of the Lean
statement are the inputs to that equality:

- Henselian lifting of residue points to integral points of a smooth model
  is KP Lemma 8.1.3 (printed p. 284; PDF p. 315). The Library proves it for a
  Henselian local domain as `reduction_surjective`.
- The congruence property of the filtration (KP Proposition B.10.10, printed
  p. 690; PDF p. 721) gives, as used in the proof of Proposition B.10.15
  (printed p. 693), that a point of `𝒯_r(𝒪)` reducing to the identity lies in
  `𝒯_{r+1}(𝒪)`. This group lies in `𝒯_s(𝒪)` for `s ≤ r + 1`. That is the
  hypothesis `M.congruenceSubgroup ≤ N.integralPoints`.
- The book takes residue points of the cokernel group scheme over the
  residue field `𝔣̄` used there. The Lean statement does not construct a
  cokernel group scheme. It takes a supplied `q : M_𝔣 ⟶ Q` whose map on
  residue points is surjective with kernel the image of `N_𝔣(𝔣)`, which are
  the properties of the residue points of the cokernel that the equality
  uses.

The authors' corrections of 1 November 2024 do not change the proof of
Proposition B.10.17. Registered source
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

## Provenance

Derived. The construction and its proof are internal and composed from the
Library's `IntegralModel.integralPointMap`, `integralPoints`,
`Hom.integralPointMap_naturality` and `Hom.map_mem_integralPoints`
(`IntegralModel`), `reduction`, `congruenceSubgroup`, `Hom.specialFibreMap`
and `Hom.reduction_naturality` (`IntegralModelReduction`), and
`integralPointMap_injective` and `reduction_surjective`
(`IntegralModel.HenselianReduction`). They also use Mathlib's quotient-group
API. No external code is adapted.

## Not claimed

- No cokernel group scheme is constructed, and no `Q` satisfying the
  hypotheses on `q` is produced.
- The isomorphism is not compared with the Lie-lattice quotient of the module
  `Langlands.GroupScheme.IntegralModel.LieLatticeReductionCokernel`, and no
  vector-group structure on `Q` is used.
