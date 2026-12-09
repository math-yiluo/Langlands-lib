# The identity component of a real similitude group

This module studies the identity component `G⁰` of the real points of a similitude group,
with the linear real reductive structure `RealReductiveGroup.identityComponent` (an open
subgroup of a real reductive group is real reductive: Wallach, *Real Reductive Groups I*
(1988), 2.1.1, p. 42). The group `⁰G` is Wallach's subgroup on which the squares of all
continuous real characters are one (1988, §2.2.2, p. 48; Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups* (2000), 0.1.6, p. 2).
The real similitude group and the twist by the image of the imaginary unit come from Kottwitz,
*Points on Some Shimura Varieties over Finite Fields* (1992), §4, pp. 385–386.

## General facts

For a linear real reductive group `R` on `G`:

- `le_zeroGroup_of_isCompact`: a compact subgroup lies in `⁰G`. The absolute values of the
  powers of a character value form a bounded set, so the value has absolute value one.
- `cartan_exp_pSpace`: the Cartan involution inverts `exp X` for `X ∈ 𝔭`, since the involution
  `g ↦ (g†)⁻¹` takes `exp X` to `exp(-X†) = exp(-X)`.
- `coe_identityComponent_cartan` and `coe_zeroReductive_cartan`: the Cartan involutions of
  `G⁰` and (for an inner-type group) of `⁰G` are restrictions of that of `G`. The three groups
  share the involution `†` and the embedding into the units of the ambient algebra.
- `zeroGroup_eq_top_of_cartan_eq_conj`: if the Cartan involution is `g ↦ c⁻¹ g c` for one
  fixed `c ∈ G`, then `⁰G = G`. Write `g = k exp X` by the Cartan decomposition
  (`cartanDecomposition`). The factor `k` lies in the compact group `K ⊆ ⁰G`. For a continuous
  character `χ`, `χ(exp X) = χ(c⁻¹ exp X c) = χ(θ(exp X)) = χ(exp X)⁻¹`, so `χ(exp X)² = 1`.
- `isInnerType_identityComponent`: if `G` is of inner type (`IsInnerType`), so is `G⁰`. The Lie
  algebras of `G⁰` and `G` are the same Lie subalgebra of the ambient algebra
  (`identityComponent_lieAlgebra`), and `Ad(g)` is conjugation by `g` on it in both cases. The
  proof replaces one Lie subalgebra by the other and compares the two adjoint maps on
  elements.

## Similitude groups

For `Rσ = similitudeReal σ h`, with multiplier `ν = multiplier σ`:

- `multiplier_pos_of_mem_connectedComponentOfOne`: `ν > 0` on `G⁰`. The values of `ν` on the
  connected set `G⁰` form a connected set of nonzero reals containing `1`.
- `multiplier_eq_one_of_mem_identityComponent_zeroGroup`: elements of `⁰(G⁰)` have
  multiplier one. Restricted to `G⁰`, `ν` is a continuous character, so `ν(g)² = 1`, and
  `ν(g) > 0`.
- `imaginaryUnitPoint`: the similitude `(h(i), 1)`, of multiplier one
  (`multiplier_imaginaryUnitPoint`). By `similitudeReal_cartan_eq_conj`, the Cartan
  involution of a multiplier-one similitude `g` is `(h(i), 1)⁻¹ g (h(i), 1)`, by the formulas
  `similitudeReal_cartan_fst_eq_smul` and `similitudeReal_cartan_snd`.
- `imaginaryUnitPoint_mem_connectedComponentOfOne`: `(h(i), 1)` lies in `G⁰`. It is the
  exponential of `Y = ((π/2) h(i), 0)`. This `Y` lies in the Lie algebra by
  `mem_similitudeReal_lieAlgebra_iff`, since `h(i) + σ(h(i)) = h(i) + h(-i) = 0`. Its
  exponential is `(h(exp(iπ/2)), e⁰) = (h(i), 1)`, as the continuous algebra map `h` commutes
  with the exponential. Exponentials lie in `G⁰` (`exp_mem_connectedComponentOfOne`).
- `mem_identityComponent_zeroGroup_of_multiplier_eq_one`: conversely, a multiplier-one
  `g ∈ G⁰` lies in `⁰(G⁰)`. Write `g = k exp X` by the Cartan decomposition of `G⁰`. The
  factor `k` lies in the compact group `K⁰ ⊆ ⁰(G⁰)`, so `ν(k) = 1` and `p = exp X` also has
  multiplier one. Then `θ(p)` is conjugate to `p` by `(h(i), 1) ∈ G⁰`, and also equal to `p⁻¹`.
  So `χ(p)² = 1` for every continuous character `χ` of `G⁰`.
- `mem_identityComponent_zeroGroup_iff`: thus `⁰(G⁰) = {g ∈ G⁰ | ν(g) = 1}`.
- `identityComponent_zeroReductive_zeroGroup_eq_top`: for `G⁰` of inner type, the group `⁰` of
  the real reductive group `⁰(G⁰)` (`zeroReductive`) is everything. Every element of `⁰(G⁰)`
  has multiplier one, so the Cartan involution of `⁰(G⁰)` is conjugation by
  `(h(i), 1) ∈ ⁰(G⁰)`, and `zeroGroup_eq_top_of_cartan_eq_conj` applies.

`exp_projections'` is a private copy of the coordinate formula for the exponential of
`SimilitudeAmbient A = (ℝ ⊗[ℚ] A) × ℝ`, the same as the private lemma in
`Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions`.

## The Harris similitude group

For Harris's unitary data `D` with signature charts `C`, the group `harrisSimilitude D C` is
the similitude realization above for `σ = D.rationalInvolution` and
`h = D.realPositiveKottwitzHom C`.

- `isConnected_multiplier_ker`, `connectedSpace_multiplier_ker`: the multiplier-one group
  `H = ker ν` is connected. By `connectedComponent_normOne`, the connected component of `1` in
  the norm-one group is its multiplier-one fibre. That fibre maps onto `H` under the inclusion
  into the similitudes.
- `multiplier_ker_subset_connectedComponent`: hence `H ⊆ G⁰`.
- `harrisIdentityComponentZeroGroupEquiv`: the group `⁰(G⁰)` of
  `(harrisSimilitude D C).identityComponent` is identified with `H`, as topological groups. Both
  directions are the identity on underlying similitudes
  (`coe_harrisIdentityComponentZeroGroupEquiv`). They are well defined by
  `mem_identityComponent_zeroGroup_iff` and `H ⊆ G⁰`.
- `connectedSpace_harrisIdentityComponent_zeroGroup`: so `⁰(G⁰)` is connected.
- `isInnerType_harrisIdentityComponent`: `G⁰` is of inner type. The Harris similitude group
  has connected real points (`harrisSimilitudeConnectedRealPoints`), hence is of inner type
  (`connectedRealPointsInnerType`), and `isInnerType_identityComponent` passes this to `G⁰`.

Together these show that the identity component of the Harris similitude group is of inner
type with connected `⁰G`, and identify that `⁰G` with `H`.
