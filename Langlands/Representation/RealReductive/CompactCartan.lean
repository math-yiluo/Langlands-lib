import Langlands.Representation.RealReductive.Cartan

/-!
# The identity component, compact Cartan subalgebras and compact Cartan subgroups

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with Lie algebra
`𝔤 = R.lieAlgebra`, Cartan involution `θ` and `𝔤 = 𝔨 ⊕ 𝔭`, this module defines:

* `R.identityComponent : RealReductiveGroup 𝔸 G⁰`, the identity component
  `G⁰ = Subgroup.connectedComponentOfOne G` with the restricted embedding (Wallach 1988, 2.1.1,
  printed p. 42: an open subgroup of a real reductive group is real reductive). `G` is locally
  connected for its exponential charts (`locallyConnectedSpace`), so `G⁰` is open; the Cartan
  involution maps `G⁰` to itself. The module proves
  `R.identityComponent.lieAlgebra = R.lieAlgebra` (`identityComponent_lieAlgebra`);
* `R.IsCompactCartan 𝔥`: `𝔥` is a Cartan subalgebra of `𝔤` contained in `𝔨`, and
  `R.HasCompactCartan`, the existence of one (Knapp 1986, §XII.7, printed p. 460);
* `R.IsEllipticCartan 𝔥`: a θ-stable Cartan subalgebra of split rank `0` (both notions of
  the module `Langlands.Representation.RealReductive.Cartan`); a compact Cartan subalgebra is
  θ-stable, of split rank `0` and elliptic;
* `R.compactCartanSubgroup 𝔥 : Subgroup G`, the centralizer
  `{g ∈ G⁰ | Ad(g) X = X for all X ∈ 𝔥}` of `𝔥` in `G⁰` (Wallach 1988, 2.3.6, printed p. 59).

The structure theory of compact Cartan subgroups (that for a compact Cartan subalgebra `𝔥` this
group is the torus `exp 𝔥`, a maximal torus of `K ∩ G⁰`) is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

include R in
/-- `G` is locally connected: it is a manifold modelled on `𝔤` for the exponential charts
(`expChartedSpace`). -/
theorem locallyConnectedSpace : LocallyConnectedSpace G := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  have : LocallyConnectedSpace R.lieAlgebra := by
    infer_instance
  exact ChartedSpace.locallyConnectedSpace R.lieAlgebra G

include R in
/-- The identity component `G⁰` is open in `G`. -/
theorem isOpen_connectedComponentOfOne :
    IsOpen ((Subgroup.connectedComponentOfOne G : Subgroup G) : Set G) := by
  have := R.locallyConnectedSpace
  exact isOpen_connectedComponent

/-- The Cartan involution maps `G⁰` to itself. -/
theorem cartan_mem_connectedComponentOfOne {g : G}
    (hg : g ∈ Subgroup.connectedComponentOfOne G) :
    R.cartan g ∈ Subgroup.connectedComponentOfOne G := by
  have h := R.continuous_cartan.image_connectedComponent_subset (1 : G)
  rw [map_one] at h
  exact h ⟨g, hg, rfl⟩

/-- `toUnits` restricted to `G⁰`. -/
def identityComponentToUnits : Subgroup.connectedComponentOfOne G →* 𝔸ˣ :=
  R.toUnits.comp (Subgroup.connectedComponentOfOne G).subtype

/-- `identityComponentToUnits g` is `toUnits g`. -/
theorem identityComponentToUnits_apply (g : Subgroup.connectedComponentOfOne G) :
    R.identityComponentToUnits g = R.toUnits g :=
  rfl

/-- The image of `G⁰` is open in the hull: `toUnits` is an open embedding of `G` into the hull,
and `G⁰` is open in `G`. -/
theorem isOpen_identityComponent_range :
    IsOpen ((R.identityComponentToUnits.range.subgroupOf R.hull : Subgroup R.hull) :
      Set R.hull) := by
  let φ : G → R.hull := fun g => ⟨R.toUnits g, R.toUnits_mem_hull g⟩
  have hemb : Topology.IsEmbedding φ :=
    R.isEmbedding.codRestrict _ (fun g => R.toUnits_mem_hull g)
  have hrange : Set.range φ = ((R.toUnits.range.subgroupOf R.hull : Subgroup R.hull) : Set R.hull) := by
    ext u
    simp only [Set.mem_range, SetLike.mem_coe, Subgroup.mem_subgroupOf, MonoidHom.mem_range, φ]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext hg⟩
  have hopen : Topology.IsOpenEmbedding φ := ⟨hemb, hrange ▸ R.isOpen_range⟩
  have himage : φ '' ((Subgroup.connectedComponentOfOne G : Subgroup G) : Set G) =
      ((R.identityComponentToUnits.range.subgroupOf R.hull : Subgroup R.hull) : Set R.hull) := by
    ext u
    simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_subgroupOf, MonoidHom.mem_range, φ]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨g, g.2, Subtype.ext hg⟩
  rw [← himage]
  exact hopen.isOpenMap _ R.isOpen_connectedComponentOfOne

/-- **The identity component of a linear real reductive group** (Wallach 1988, 2.1.1,
printed p. 42: an open subgroup of a real reductive group is real reductive): the identity
component `G⁰ = Subgroup.connectedComponentOfOne G`, with the involution, the equations and the
hull of `R` and the restriction of `toUnits`. -/
def identityComponent : RealReductiveGroup 𝔸 (Subgroup.connectedComponentOfOne G) where
  dagger := R.dagger
  dagger_isPositive := R.dagger_isPositive
  toUnits := R.identityComponentToUnits
  isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  equations := R.equations
  equations_le := R.equations_le
  hull := R.hull
  mem_hull := R.mem_hull
  dagger_mem_hull := R.dagger_mem_hull
  range_le := by
    rintro _ ⟨g, rfl⟩
    exact R.toUnits_mem_hull g
  isOpen_range := R.isOpen_identityComponent_range
  dagger_mem_range g := by
    refine ⟨⟨R.cartan (g : G)⁻¹, R.cartan_mem_connectedComponentOfOne
      (Subgroup.inv_mem _ g.2)⟩, ?_⟩
    simp only [identityComponentToUnits_apply, toUnits_cartan, map_inv, cartanUnits_apply,
      inv_inv]

/-- The embedding of `R.identityComponent` is `toUnits` on `G⁰`. -/
@[simp] theorem identityComponent_toUnits (g : Subgroup.connectedComponentOfOne G) :
    R.identityComponent.toUnits g = R.toUnits g :=
  rfl

/-- The exponential map of `G` takes values in `G⁰`. -/
theorem exp_mem_connectedComponentOfOne (X : R.lieAlgebra) :
    R.exp X ∈ Subgroup.connectedComponentOfOne G := by
  let := moduleNormedRing 𝔸
  have h0 : R.exp 0 = 1 := R.toUnits_injective (Units.ext (by
    rw [R.coe_toUnits_exp, ZeroMemClass.coe_zero, NormedSpace.exp_zero, map_one,
      Units.val_one]))
  have := IsModuleTopology.toContinuousSMul ℝ 𝔸
  have hs : Continuous fun t : ℝ => t • X :=
    (continuous_id.smul continuous_const).subtype_mk _
  have hc : Continuous fun t : ℝ => R.exp (t • X) := R.continuous_exp.comp hs
  have h1 : (1 : G) ∈ Set.range fun t : ℝ => R.exp (t • X) := ⟨0, by simp [h0]⟩
  exact (isPreconnected_range hc).subset_connectedComponent h1 ⟨1, by simp⟩

/-- **The Lie algebra of `G⁰` is that of `G`**, as Lie subalgebras of `𝔸`: the curves
`t ↦ exp (t X)` of `G` lie in `G⁰`. -/
theorem identityComponent_lieAlgebra : R.identityComponent.lieAlgebra = R.lieAlgebra := by
  let := moduleNormedRing 𝔸
  ext X
  refine R.identityComponent.mem_lieAlgebra.trans (Iff.trans ?_ R.mem_lieAlgebra.symm)
  constructor
  · intro h t
    obtain ⟨g, hg⟩ := h t
    exact ⟨g, hg⟩
  · intro h t
    have hX : X ∈ R.lieAlgebra := R.mem_lieAlgebra.2 h
    refine ⟨⟨R.exp (t • ⟨X, hX⟩), R.exp_mem_connectedComponentOfOne _⟩, ?_⟩
    rw [identityComponent_toUnits, R.coe_toUnits_exp]
    rfl

/-! ## Compact Cartan subalgebras and subgroups -/

/-- **Compact Cartan subalgebras**: `𝔥` is a Cartan subalgebra of `𝔤` (D14.1,
`IsCartanSubalgebra`) contained in `𝔨 = R.realKAlgebra` (Knapp 1986, §XII.7, printed p. 460:
`rank G = rank K`, a Cartan subalgebra `𝔟 ⊆ 𝔨`). -/
def IsCompactCartan (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  R.IsCartanSubalgebra 𝔥 ∧ 𝔥 ≤ R.realKAlgebra

/-- `G` has a compact Cartan subalgebra. -/
def HasCompactCartan : Prop :=
  ∃ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔥

/-- **Elliptic Cartan subalgebras**: θ-stable Cartan subalgebras of split rank `0` (D14.1),
so that `𝔥 ∩ 𝔭` has the dimension of the split central part `𝔞_G`. -/
def IsEllipticCartan (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  R.IsThetaStableCartan 𝔥 ∧ R.splitRank 𝔥 = 0

/-- **The compact Cartan subgroup of `𝔥`**: the centralizer
`B = {g ∈ G⁰ | Ad(g) X = X for all X ∈ 𝔥}` of `𝔥` in the identity component `G⁰`
(Wallach 1988, 2.3.6, printed p. 59, for the connected group `G⁰`). It is defined for every
Lie subalgebra `𝔥`; for a compact Cartan subalgebra it is Knapp's compact Cartan subgroup. -/
def compactCartanSubgroup (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Subgroup G where
  carrier := {g | g ∈ Subgroup.connectedComponentOfOne G ∧ ∀ X ∈ 𝔥, R.adjoint g X = X}
  one_mem' := ⟨Subgroup.one_mem _, fun X _ => by rw [map_one]; rfl⟩
  mul_mem' {a b} ha hb := ⟨Subgroup.mul_mem _ ha.1 hb.1, fun X hX => by
    rw [map_mul, LinearEquiv.mul_apply, hb.2 X hX, ha.2 X hX]⟩
  inv_mem' {a} ha := ⟨Subgroup.inv_mem _ ha.1, fun X hX => by
    rw [map_inv]
    apply (R.adjoint a).injective
    rw [← LinearEquiv.mul_apply, mul_inv_cancel]
    exact (ha.2 X hX).symm⟩

/-- `g ∈ B` if and only if `g ∈ G⁰` and `Ad(g)` fixes every element of `𝔥`. -/
theorem mem_compactCartanSubgroup {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {g : G} :
    g ∈ R.compactCartanSubgroup 𝔥 ↔
      g ∈ Subgroup.connectedComponentOfOne G ∧ ∀ X ∈ 𝔥, R.adjoint g X = X :=
  Iff.rfl

/-- `B` lies in `G⁰`. -/
theorem compactCartanSubgroup_le_connectedComponentOfOne (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    R.compactCartanSubgroup 𝔥 ≤ Subgroup.connectedComponentOfOne G :=
  fun _ hg => hg.1

/-- A compact Cartan subalgebra is θ-stable: θ is the identity on `𝔨`. -/
theorem IsCompactCartan.isThetaStableCartan {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h : R.IsCompactCartan 𝔥) : R.IsThetaStableCartan 𝔥 := by
  refine ⟨h.1, ?_⟩
  ext X
  simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rwa [R.mem_realKAlgebra_iff_lieCartan.1 (h.2 hY)]
  · intro hX
    exact ⟨X, hX, R.mem_realKAlgebra_iff_lieCartan.1 (h.2 hX)⟩

/-- A compact Cartan subalgebra has split rank `0`: it meets `𝔭` in `0`. -/
theorem IsCompactCartan.splitRank_eq_zero {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h : R.IsCompactCartan 𝔥) : R.splitRank 𝔥 = 0 := by
  have hbot : 𝔥.toSubmodule ⊓ R.pSpace = ⊥ := by
    refine eq_bot_iff.2 fun X hX => ?_
    have hk : X ∈ R.realKAlgebra.toSubmodule := h.2 hX.1
    exact (Submodule.disjoint_def.1 R.isCompl_realKAlgebra_pSpace.disjoint) X hk hX.2
  unfold splitRank
  rw [hbot, finrank_bot, Nat.zero_sub]

/-- A compact Cartan subalgebra is elliptic. -/
theorem IsCompactCartan.isEllipticCartan {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h : R.IsCompactCartan 𝔥) : R.IsEllipticCartan 𝔥 :=
  ⟨h.isThetaStableCartan, h.splitRank_eq_zero⟩

end RealReductiveGroup

end Langlands.RealReductive
