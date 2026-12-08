# The identity component, compact Cartan subalgebras and compact Cartan subgroups

Module `Langlands.Representation.RealReductive.CompactCartan`, namespace
`Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group
(module `Langlands.Representation.RealReductive.Basic`), with Lie algebra `𝔤 = R.lieAlgebra`,
Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭` (`𝔨 = R.realKAlgebra`, the `X` with `X† = −X`;
`𝔭 = R.pSpace`, the `X` with `X† = X`), the differential `θ = R.lieCartan` of the Cartan
involution (module `Langlands.Representation.RealReductive.LieAlgebra`) and the adjoint
representation `R.adjoint : G →* (𝔤 ≃ₗ[ℝ] 𝔤)`, `Ad(g)X = gXg⁻¹` (module
`Langlands.Representation.RealReductive.InnerType`). The module is the item D7.1′ of the
design note `notes/representation/real-reductive-groups-design.md` (work package WP7). It
uses the Cartan subalgebras, θ-stable Cartan subalgebras and split rank of the module
`Langlands.Representation.RealReductive.Cartan` (item D14.1).

## The identity component

- `R.locallyConnectedSpace : LocallyConnectedSpace G`. For the exponential charts
  `R.expChartedSpace` (module `…RealReductive.LieAlgebra`), `G` is a charted space modelled on
  the finite-dimensional normed space `𝔤`, which is locally connected (Mathlib
  `ChartedSpace.locallyConnectedSpace`).
- `R.isOpen_connectedComponentOfOne`: the identity component
  `G⁰ = Subgroup.connectedComponentOfOne G` is open in `G` (Mathlib
  `isOpen_connectedComponent`).
- `R.cartan_mem_connectedComponentOfOne`: the Cartan involution `θ(g) = (g†)⁻¹`
  (`R.cartan`) maps `G⁰` to itself, as a continuous map fixing `1` maps the component of `1`
  into itself.
- `R.identityComponentToUnits : G⁰ →* 𝔸ˣ` is `toUnits` restricted to `G⁰`, and
  `R.isOpen_identityComponent_range` says that its image is open in the hull: the corestriction
  of `toUnits` to the hull is an embedding whose image is open (the field `isOpen_range`), hence
  an open embedding, and it maps the open set `G⁰` to the image of `G⁰`.
- `R.identityComponent : RealReductiveGroup 𝔸 G⁰` has the involution `†`, the equations and
  the hull of `R`, and the embedding `identityComponentToUnits` (`identityComponent_toUnits`,
  by `rfl`). The embedding is that of `R` composed with the inclusion of `G⁰`; the image of
  `G⁰` lies in the hull and is open in it; and it is stable under `†`: for `g ∈ G⁰` the
  element `θ(g⁻¹)` lies in `G⁰` and `toUnits(θ(g⁻¹)) = (toUnits(g⁻¹)†)⁻¹ = toUnits(g)†`. This
  is Wallach's observation (1988, 2.1.1, printed p. 42) that an open subgroup of a real
  reductive group is again real reductive, for the open subgroup `G⁰`.
- `R.exp_mem_connectedComponentOfOne X`: `exp X ∈ G⁰` for `X ∈ 𝔤`, as `t ↦ exp(tX)` is a
  continuous curve in `G` from `exp 0 = 1` (module `…RealReductive.LieAlgebra`, `R.exp`,
  `continuous_exp`, `coe_toUnits_exp`).
- `R.identityComponent_lieAlgebra : R.identityComponent.lieAlgebra = R.lieAlgebra`, an
  equality of Lie subalgebras of `𝔸`. `X` lies in the Lie algebra of a linear real reductive
  group if every `exp(tX)` lies in its image (`mem_lieAlgebra`). An element of `G⁰` is one of
  `G`, and conversely `exp(tX) = exp(t • X)` with `X ∈ 𝔤` lies in `G⁰` by the previous item.
  Objects of `R` and `R.identityComponent` are compared through this equality, for instance by
  Mathlib's `LieSubalgebra.equivOfEq`; the two Lie algebras are not equal by definition.

## Compact and elliptic Cartan subalgebras

For a Lie subalgebra `𝔥 : LieSubalgebra ℝ R.lieAlgebra`:

- `R.IsCompactCartan 𝔥 : Prop` is `R.IsCartanSubalgebra 𝔥 ∧ 𝔥 ≤ R.realKAlgebra`: `𝔥` is a
  Cartan subalgebra of `𝔤` (Mathlib's nilpotent and self-normalizing subalgebras) contained in
  `𝔨`. This is Knapp's hypothesis `rank G = rank K` with a Cartan subalgebra `𝔟 ⊆ 𝔨` (Knapp
  1986, §XII.7, printed p. 460).
- `R.HasCompactCartan : Prop` is `∃ 𝔥, R.IsCompactCartan 𝔥`. The module does not compare
  `R.identityComponent.HasCompactCartan` with `R.HasCompactCartan`; the comparison goes
  through `identityComponent_lieAlgebra`.
- `R.IsEllipticCartan 𝔥 : Prop` is `R.IsThetaStableCartan 𝔥 ∧ R.splitRank 𝔥 = 0`: a
  θ-stable Cartan subalgebra whose intersection with `𝔭` has the dimension of the split
  central part `𝔞_G = R.lieSplitComponent` (subtraction in `ℕ`, module
  `…RealReductive.Cartan`). It is the Lie algebra notion used for the infinitesimal character
  of a parameter with a split central part; no group is attached to it here.
- `IsCompactCartan.isThetaStableCartan`: a compact Cartan subalgebra is θ-stable, as
  `θ X = X` for `X ∈ 𝔨` (`mem_realKAlgebra_iff_lieCartan`).
- `IsCompactCartan.splitRank_eq_zero`: its split rank is `0`, as `𝔥 ∩ 𝔭 ⊆ 𝔨 ∩ 𝔭 = 0`
  (`isCompl_realKAlgebra_pSpace`).
- `IsCompactCartan.isEllipticCartan`: hence it is elliptic.

## The compact Cartan subgroup

- `R.compactCartanSubgroup 𝔥 : Subgroup G` is
  `B = {g ∈ G⁰ : Ad(g)X = X for all X ∈ 𝔥}`, the centralizer of `𝔥` in the identity component
  (`mem_compactCartanSubgroup`; `compactCartanSubgroup_le_connectedComponentOfOne`). It is
  Wallach's Cartan subgroup (1988, 2.3.6, printed p. 59) of the connected group `G⁰`, not of
  `G` or of `⁰G` (compare `R.cartanSubgroup 𝔥`, the centralizer of `𝔥` in `⁰G`, module
  `…RealReductive.Cartan`). It is defined for every `𝔥`.

For a compact Cartan subalgebra `𝔥`, `B` is the torus `exp 𝔥`: Knapp's compact Cartan
subgroup, the analytic subgroup with Lie algebra `𝔥` (Knapp 1986, printed pp. 310 and 460),
a maximal torus of `K ∩ G⁰`. The argument, recorded in the design note: by the Cartan
decomposition, an element `k exp X` of `B` (`k ∈ K ∩ G⁰`, `X ∈ 𝔭`) has `exp 2X` fixing `𝔥`,
so `ad X = 0` on `𝔥` and `X ∈ 𝔥 ∩ 𝔭 = 0`; then `B` is the centralizer of the maximal abelian
subalgebra `𝔥` of `𝔨` in the connected compact group `K ∩ G⁰`, which is the maximal torus
with Lie algebra `𝔥` (Knapp 1986, Corollary 4.23 and §IV.9, printed p. 101). This module does
not prove these facts.

## Sources

- N. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 2.1.1 (printed p. 42), the
  definition of a real reductive group and its open subgroups; 2.3.6 (printed p. 59), the
  Cartan subgroup as the centralizer of a Cartan subalgebra.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XII.7 (printed p. 460), `rank G = rank K` and the compact
  Cartan subgroup `B` with Lie algebra `𝔟 ⊆ 𝔨`; Chapter IX (printed p. 310), `B` the analytic
  subgroup with Lie algebra `𝔟`; §IV.9 (printed p. 101) and Corollary 4.23, the centralizer of
  a maximal torus of a compact connected group.
