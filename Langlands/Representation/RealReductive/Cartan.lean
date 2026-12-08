import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SplitComponent
import Mathlib.Algebra.Lie.CartanSubalgebra

/-!
# Cartan subalgebras, Cartan subgroups, split rank and Weyl groups

Following Wallach, *Real Reductive Groups I* (1988), §2.3–2.4 (printed pp. 56–62), for a linear
real reductive group `R : RealReductiveGroup 𝔸 G` with Lie algebra `𝔤 = R.lieAlgebra` this
module defines:

* `R.IsCartanSubalgebra 𝔥`: `𝔥` is a Cartan subalgebra of `𝔤` in Mathlib's sense
  (`LieSubalgebra.IsCartanSubalgebra`: nilpotent and self-normalizing);
* `R.cartanSubgroup 𝔥`: the subgroup `H = {g ∈ ⁰G | Ad(g) X = X for all X ∈ 𝔥}` of
  `⁰G = R.zeroGroup`, the centralizer of `𝔥` in `⁰G` (Wallach 1988, 2.3.6, printed p. 59);
* `R.IsThetaStableCartan 𝔥`: `𝔥` is a Cartan subalgebra with `θ 𝔥 = 𝔥` for the differential
  `θ = R.lieCartan` of the Cartan involution;
* `R.splitRank 𝔥`: `dim 𝔞 - dim 𝔞_G`, with `𝔞 = 𝔥 ∩ 𝔭` and `𝔞_G = R.lieSplitComponent`;
* `R.cartanWeylGroup 𝔥`: the group `W(⁰G, H) = N_{⁰G}(H) / H`.

The definitions are made for every `R` and every Lie subalgebra `𝔥`; the split rank is
meaningful for θ-stable Cartan subalgebras, for which `𝔥 = (𝔥 ∩ 𝔨) ⊕ (𝔥 ∩ 𝔭)`. The module
proves no structure theorem.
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

/-- **Cartan subalgebras of `𝔤`**: `𝔥` is a Cartan subalgebra of `R.lieAlgebra` in Mathlib's
sense, nilpotent and equal to its own normalizer. -/
def IsCartanSubalgebra (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  𝔥.IsCartanSubalgebra

/-- **The Cartan subgroup of `⁰G` of a Lie subalgebra `𝔥`** (Wallach 1988, 2.3.6, printed
p. 59): the elements `g` of `⁰G = R.zeroGroup` with `Ad(g) X = X` for every `X ∈ 𝔥`. -/
def cartanSubgroup (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Subgroup R.zeroGroup where
  carrier := {g | ∀ X ∈ 𝔥, R.adjoint (g : G) X = X}
  one_mem' X _ := by
    rw [OneMemClass.coe_one, map_one]
    rfl
  mul_mem' {a b} ha hb X hX := by
    rw [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply, hb X hX, ha X hX]
  inv_mem' {a} ha X hX := by
    rw [InvMemClass.coe_inv, map_inv]
    apply (R.adjoint (a : G)).injective
    rw [← LinearEquiv.mul_apply, mul_inv_cancel]
    exact (ha X hX).symm

/-- `g ∈ H` if and only if `Ad(g)` fixes every element of `𝔥`. -/
theorem mem_cartanSubgroup {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {g : R.zeroGroup} :
    g ∈ R.cartanSubgroup 𝔥 ↔ ∀ X ∈ 𝔥, R.adjoint (g : G) X = X :=
  Iff.rfl

/-- **θ-stable Cartan subalgebras**: `𝔥` is a Cartan subalgebra of `𝔤` and `θ 𝔥 = 𝔥` for the
differential `θ = R.lieCartan` (`X ↦ -X†`) of the Cartan involution (Wallach 1988, 2.1.1,
printed p. 42, for `θ`; 2.3.3, printed p. 57, for θ-invariant Cartan subalgebras). -/
def IsThetaStableCartan (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  R.IsCartanSubalgebra 𝔥 ∧ 𝔥.toSubmodule.map R.lieCartan = 𝔥.toSubmodule

/-- **The split rank** of (the Cartan subgroup of) a θ-stable Cartan subalgebra `𝔥`:
`dim 𝔞 - dim 𝔞_G`, where `𝔞 = 𝔥 ∩ 𝔭` and `𝔞_G = 𝔭 ∩ 𝔷(𝔤) = R.lieSplitComponent`. -/
def splitRank (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : ℕ :=
  Module.finrank ℝ ↥(𝔥.toSubmodule ⊓ R.pSpace) - Module.finrank ℝ R.lieSplitComponent

/-- **The Weyl group `W(⁰G, H) = N_{⁰G}(H) / H`** of the Cartan subgroup `H` of `𝔥`: the
normalizer of `H` in `⁰G` modulo `H` (compare Wallach 1988, 2.4.3, printed p. 62, where
`W_j = N_j / H_j` with `N_j` the stabilizer of `𝔥_j` under `Ad`). -/
abbrev cartanWeylGroup (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Type v :=
  (Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup)) ⧸
    (R.cartanSubgroup 𝔥).subgroupOf
      (Subgroup.normalizer (R.cartanSubgroup 𝔥 : Set R.zeroGroup))

end RealReductiveGroup

end Langlands.RealReductive
