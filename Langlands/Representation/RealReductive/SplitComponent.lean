import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.Algebra.Lie.Abelian
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Support

/-!
# The split component, `⁰G`, central characters and the test functions `C_c^∞(G, χ)`

Following Wallach, *Real Reductive Groups I* (1988), §§2.2.1–2.2.2 (printed p. 48), for a
linear real reductive group `R : RealReductiveGroup 𝔸 G` this module defines:

* `R.lieSplitComponent`: the standard split component `𝔰 = 𝔭 ∩ 𝔷(𝔤)` of the Lie algebra, the
  elements of `R.pSpace` in the centre `LieAlgebra.center ℝ R.lieAlgebra`; it is abelian
  (`lie_eq_zero_of_mem_lieSplitComponent`);
* `R.splitComponent`: the standard split component `S = exp 𝔰` of `G`, a subgroup because the
  exponentials of commuting elements multiply (`exp_add_of_commute`);
* `R.zeroGroup`: the group `⁰G = {g | χ(g)² = 1 for every continuous homomorphism χ : G → ℝˣ}`,
  equivalently `⋂_χ ker |χ|` (`mem_zeroGroup_iff_abs`; Borel–Wallach 2000, 0.1.6, printed
  p. 2), a normal subgroup (`zeroGroup_normal`), closed (`isClosed_zeroGroup`);
* `HasCentralCharacter R π χ`: the centre of `G` acts in the representation `π` by the
  character `χ` (Borel–Wallach 2000, 0.2.7–0.2.8, printed p. 4);
* `TestFunction R χ`: the complex vector space `C_c^∞(G, χ)` of functions `f : G → ℂ` that are
  smooth for the exponential charts `R.expChartedSpace`, whose restriction to `⁰G` has compact
  support, and with `f (a g) = χ(a) f(g)` for `a ∈ S`, where `χ` is a character of
  `R.splitComponent` (Clozel–Delorme 1985, remark on printed p. 387).

Every definition is made for every `R`. Without a hypothesis on the action of `G` on the
centre of its Lie algebra (Wallach's `G = G⁺`, Borel–Wallach's connected type), `S` need not be
central in `G` and `G` need not be the product `S × ⁰G`; this module proves neither.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

/-! ## The exponential on commuting elements -/

/-- `exp 0 = 1`. -/
@[simp] theorem exp_zero : R.exp 0 = 1 := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  apply R.toUnits_injective
  apply Units.ext
  rw [coe_toUnits_exp, map_one, Units.val_one, ZeroMemClass.coe_zero, NormedSpace.exp_zero]

/-- **Exponentials of commuting elements multiply**: if `X` and `Y` commute in `𝔸`, then
`exp (X + Y) = exp X * exp Y`. -/
theorem exp_add_of_commute {X Y : R.lieAlgebra} (h : Commute (X : 𝔸) (Y : 𝔸)) :
    R.exp (X + Y) = R.exp X * R.exp Y := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  apply R.toUnits_injective
  apply Units.ext
  rw [map_mul, Units.val_mul, coe_toUnits_exp, coe_toUnits_exp, coe_toUnits_exp,
    AddMemClass.coe_add, exp_add_of_commute' h]

/-- `exp (-X) = (exp X)⁻¹`. -/
theorem exp_neg (X : R.lieAlgebra) : R.exp (-X) = (R.exp X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.exp_add_of_commute ((Commute.refl (X : 𝔸)).neg_left),
    neg_add_cancel, exp_zero]

/-! ## The split component of the Lie algebra -/

/-- An element of the centre of `R.lieAlgebra` commutes in `𝔸` with every element of
`R.lieAlgebra`: the bracket is the commutator. -/
theorem commute_of_mem_center {X : R.lieAlgebra}
    (hX : X ∈ LieAlgebra.center ℝ R.lieAlgebra) (Y : R.lieAlgebra) :
    Commute (X : 𝔸) (Y : 𝔸) := by
  have h := congrArg Subtype.val
    ((LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra X).1 hX Y)
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] at h
  exact (sub_eq_zero.1 h).symm

/-- **The standard split component `𝔰 = 𝔭 ∩ 𝔷(𝔤)` of the Lie algebra** (Wallach 1988, 2.2.1,
printed p. 48): the elements of `R.pSpace` (`X† = X`) that lie in the centre of
`R.lieAlgebra`. -/
def lieSplitComponent : Submodule ℝ R.lieAlgebra :=
  R.pSpace ⊓ (LieAlgebra.center ℝ R.lieAlgebra).toSubmodule

/-- `X ∈ 𝔰` if and only if `X ∈ 𝔭` and `X` is central in `R.lieAlgebra`. -/
theorem mem_lieSplitComponent {X : R.lieAlgebra} :
    X ∈ R.lieSplitComponent ↔ X ∈ R.pSpace ∧ X ∈ LieAlgebra.center ℝ R.lieAlgebra :=
  Iff.rfl

/-- `X ∈ 𝔰` if and only if `X† = X` and `X` commutes in `𝔸` with every element of
`R.lieAlgebra`. -/
theorem mem_lieSplitComponent_iff_commute {X : R.lieAlgebra} :
    X ∈ R.lieSplitComponent ↔
      R.dagger (X : 𝔸) = X ∧ ∀ Y : R.lieAlgebra, Commute (X : 𝔸) (Y : 𝔸) := by
  rw [mem_lieSplitComponent, mem_pSpace]
  refine and_congr Iff.rfl ⟨fun hX Y => R.commute_of_mem_center hX Y, fun hX => ?_⟩
  rw [LieModule.mem_maxTrivSubmodule]
  intro Y
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, ZeroMemClass.coe_zero,
    sub_eq_zero]
  exact (hX Y).eq.symm

/-- Elements of `𝔰` commute in `𝔸` with every element of `R.lieAlgebra`. -/
theorem commute_of_mem_lieSplitComponent {X : R.lieAlgebra} (hX : X ∈ R.lieSplitComponent)
    (Y : R.lieAlgebra) : Commute (X : 𝔸) (Y : 𝔸) :=
  R.commute_of_mem_center hX.2 Y

/-- **`𝔰` is abelian**: the bracket of two of its elements vanishes. -/
theorem lie_eq_zero_of_mem_lieSplitComponent {X Y : R.lieAlgebra}
    (hX : X ∈ R.lieSplitComponent) (_hY : Y ∈ R.lieSplitComponent) : ⁅X, Y⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, ZeroMemClass.coe_zero,
    sub_eq_zero]
  exact (R.commute_of_mem_lieSplitComponent hX Y).eq

/-! ## The split component of `G` -/

/-- **The standard split component `S = exp 𝔰` of `G`** (Wallach 1988, 2.2.2, printed p. 48):
the image under `R.exp` of `R.lieSplitComponent`. It is a subgroup because `𝔰` is abelian, so
that `exp (X + Y) = exp X exp Y` and `exp (-X) = (exp X)⁻¹` on `𝔰`. -/
def splitComponent : Subgroup G where
  carrier := R.exp '' (R.lieSplitComponent : Set R.lieAlgebra)
  one_mem' := ⟨0, R.lieSplitComponent.zero_mem, R.exp_zero⟩
  mul_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X + Y, R.lieSplitComponent.add_mem hX hY,
      R.exp_add_of_commute (R.commute_of_mem_lieSplitComponent hX Y)⟩
  inv_mem' := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, R.lieSplitComponent.neg_mem hX, R.exp_neg X⟩

/-- `g ∈ S` if and only if `g = exp X` for some `X ∈ 𝔰`. -/
theorem mem_splitComponent {g : G} :
    g ∈ R.splitComponent ↔ ∃ X ∈ R.lieSplitComponent, R.exp X = g :=
  Iff.rfl

/-- `exp X ∈ S` for `X ∈ 𝔰`. -/
theorem exp_mem_splitComponent {X : R.lieAlgebra} (hX : X ∈ R.lieSplitComponent) :
    R.exp X ∈ R.splitComponent :=
  ⟨X, hX, rfl⟩

/-! ## The group `⁰G` -/

/-- **The group `⁰G`** (Wallach 1988, 2.2.2, printed p. 48; Borel–Wallach 2000, 0.1.6, printed
p. 2, and 0.3.2, printed p. 5): the elements `g` with `χ(g)² = 1` for every continuous
homomorphism `χ : G → ℝˣ`. The condition depends only on the topological group `G`, not on the
rest of the structure `R`. -/
@[nolint unusedArguments]
def zeroGroup (_R : RealReductiveGroup 𝔸 G) : Subgroup G where
  carrier := {g | ∀ χ : G →* ℝˣ, Continuous χ → χ g ^ 2 = 1}
  one_mem' χ _ := by rw [map_one, one_pow]
  mul_mem' {g h} hg hh χ hχ := by rw [map_mul, mul_pow, hg χ hχ, hh χ hχ, one_mul]
  inv_mem' {g} hg χ hχ := by rw [map_inv, inv_pow, hg χ hχ, inv_one]

/-- `g ∈ ⁰G` if and only if `χ(g)² = 1` for every continuous homomorphism `χ : G → ℝˣ`. -/
theorem mem_zeroGroup {g : G} :
    g ∈ R.zeroGroup ↔ ∀ χ : G →* ℝˣ, Continuous χ → χ g ^ 2 = 1 :=
  Iff.rfl

/-- `g ∈ ⁰G` if and only if `|χ(g)| = 1` for every continuous homomorphism `χ : G → ℝˣ`: the
form `⁰G = ⋂_χ ker |χ|` of Borel–Wallach 2000, 0.1.6 (printed p. 2). -/
theorem mem_zeroGroup_iff_abs {g : G} :
    g ∈ R.zeroGroup ↔ ∀ χ : G →* ℝˣ, Continuous χ → |((χ g : ℝˣ) : ℝ)| = 1 := by
  refine forall_congr' fun χ => imp_congr_right fun _ => ?_
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  constructor
  · intro h
    have h' := (sq_eq_sq_iff_abs_eq_abs ((χ g : ℝˣ) : ℝ) 1).1 (h.trans (one_pow 2).symm)
    rwa [abs_one] at h'
  · intro h
    rw [← sq_abs, h, one_pow]

/-- `⁰G` is a normal subgroup. -/
theorem zeroGroup_normal : R.zeroGroup.Normal where
  conj_mem g hg h χ hχ := by
    rw [map_mul, map_mul, map_inv, mul_comm (χ h), mul_inv_cancel_right, hg χ hχ]

/-- `⁰G` is closed: it is an intersection of preimages of `{1}` under continuous maps. -/
theorem isClosed_zeroGroup : IsClosed (R.zeroGroup : Set G) := by
  have h : (R.zeroGroup : Set G) =
      ⋂ χ : {χ : G →* ℝˣ // Continuous χ}, (fun g => χ.1 g ^ 2) ⁻¹' {1} := by
    ext g
    simp only [mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    exact Iff.rfl
  rw [h]
  exact isClosed_iInter fun χ => isClosed_singleton.preimage (χ.2.pow 2)

end RealReductiveGroup

/-! ## Central characters -/

/-- **A central character** (Borel–Wallach 2000, 0.2.7–0.2.8, printed p. 4): the representation
`π` of `G` has central character `χ` if every `z` in the centre `Subgroup.center G` of `G` acts
by the scalar `χ z`. The structure `R` only fixes the group; the condition does not use it. -/
@[nolint unusedArguments]
def HasCentralCharacter (_R : RealReductiveGroup 𝔸 G) {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) (χ : Subgroup.center G →* ℂˣ) : Prop :=
  ∀ (z : Subgroup.center G) (v : V), π z v = (χ z : ℂ) • v

/-! ## Test functions -/

/-- **The test functions `C_c^∞(G, χ)`** for a character `χ` of the split component
`R.splitComponent` (Clozel–Delorme 1985, remark on printed p. 387: functions compactly supported
modulo a non-compact centre that transform under it by a character): the complex functions `f`
on `G` that are smooth for the exponential charts `R.expChartedSpace`, whose restriction to
`R.zeroGroup` (with the subspace topology) has compact support, and with `f (a g) = χ(a) f(g)`
for `a ∈ R.splitComponent` and `g ∈ G`. A complex subspace of `G → ℂ`. -/
def TestFunction (χ : R.splitComponent →* ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f |
    (letI := moduleNormedRing 𝔸
     letI := moduleNormedAlgebra 𝔸
     letI := R.expChartedSpace
     ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧
    HasCompactSupport (fun g : R.zeroGroup => f g) ∧
    ∀ (a : R.splitComponent) (g : G), f (a * g) = (χ a : ℂ) * f g}
  zero_mem' := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    refine ⟨contMDiff_const, HasCompactSupport.zero, fun a g => ?_⟩
    simp
  add_mem' {f f'} hf hf' := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨hs, hc, hχ⟩ := hf
    obtain ⟨hs', hc', hχ'⟩ := hf'
    have hs : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := hs
    have hs' : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f' := hs'
    refine ⟨hs.add hs', hc.add hc', fun a g => ?_⟩
    simp only [Pi.add_apply, hχ a g, hχ' a g, mul_add]
  smul_mem' c f hf := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    obtain ⟨hs, hc, hχ⟩ := hf
    have hs : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := hs
    refine ⟨(contDiff_const_smul c).comp_contMDiff hs, ?_, fun a g => ?_⟩
    · exact hc.mul_left (f := fun _ => c)
    · simp only [Pi.smul_apply, smul_eq_mul, hχ a g]
      ring

/-- Membership in `C_c^∞(G, χ)`. -/
theorem mem_testFunction {χ : R.splitComponent →* ℂˣ} {f : G → ℂ} :
    f ∈ TestFunction R χ ↔
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧
      HasCompactSupport (fun g : R.zeroGroup => f g) ∧
      ∀ (a : R.splitComponent) (g : G), f (a * g) = (χ a : ℂ) * f g :=
  Iff.rfl

end Langlands.RealReductive
