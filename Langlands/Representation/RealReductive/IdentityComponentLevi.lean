import Langlands.Representation.RealReductive.IdentityComponentParabolic
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalWeightConull

/-! # A parabolic pair on the identity component and its zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace Langlands.RealReductive
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "H" => Subgroup.connectedComponentOfOne G

namespace RealReductiveGroup
variable (R)

theorem mem_identityComponent_maximalCompact_iff (g : H) :
    g ∈ R.identityComponent.maximalCompact ↔ (g : G) ∈ R.maximalCompact := by
  rw [mem_maximalCompact_iff_dagger_mul_self, mem_maximalCompact_iff_dagger_mul_self]
  rfl

/-- The compact subgroup of the identity component, included in the full compact subgroup. -/
def identityCompactInclusion : R.identityComponent.maximalCompact →* R.maximalCompact where
  toFun k := ⟨k.val, (R.mem_identityComponent_maximalCompact_iff _).mp k.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_identityCompactInclusion : Continuous R.identityCompactInclusion :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

end RealReductiveGroup

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- Restrict a parabolic pair to the identity component with the same regular element. -/
def componentPair : ParabolicPair R.identityComponent where
  splitPart := P.splitPart
  splitPart_le := by rw [R.identityComponent_lieAlgebra]; exact P.splitPart_le
  dagger_eq := P.dagger_eq
  commute := P.commute
  mem_splitPart := by rw [R.identityComponent_lieAlgebra]; exact P.mem_splitPart
  regular := P.regular
  regular_mem := P.regular_mem
  regular_spec := by rw [R.identityComponent_lieAlgebra]; exact P.regular_spec


theorem componentPair_rho : P.componentPair.rho = P.rho := by
  have he : P.componentPair.rootSpace = P.rootSpace :=
    funext fun α => (R.ambientParabolicPair_rootSpace P.componentPair α).symm
  have hs : P.componentPair.positiveRoots = P.positiveRoots := by
    ext α
    change (α ≠ 0 ∧ P.componentPair.rootSpace α ≠ ⊥) ∧ 0 < α P.regularElement ↔ _
    rw [he]
    rfl
  unfold rho
  rw [he, hs]
  rfl

theorem componentPair_splitPartExp (X : P.splitPart) :
    ((P.componentPair.splitPartExp X : H) : G) = (P.splitPartExp X : G) := by
  rw [coe_splitPartExp, coe_splitPartExp, R.identityComponent_exp_coe]
  rfl

theorem componentPair_levi (z : H) :
    z ∈ P.componentPair.leviSubgroup ↔ (z : G) ∈ P.leviSubgroup := Iff.rfl

theorem componentPair_nilradical_map :
    P.componentPair.nilradicalSubgroup.map (H).subtype = P.nilradicalSubgroup :=
  R.map_identityComponent_nilradicalSubgroup P.componentPair

theorem nilradicalSubgroup_le_component : P.nilradicalSubgroup ≤ H := by
  rw [← P.componentPair_nilradical_map]
  rintro _ ⟨n,_,rfl⟩
  exact n.property

theorem componentPair_inducing (s : H) :
    s ∈ P.componentPair.inducingSubgroup ↔ (s : G) ∈ P.inducingSubgroup := by
  constructor
  · intro hs
    obtain ⟨z,hz,n,hn,rfl⟩ := P.componentPair.exists_eq_mul_of_mem_inducingSubgroup hs
    exact P.inducingSubgroup.mul_mem (P.leviSubgroup_le_inducingSubgroup hz)
      (P.nilradicalSubgroup_le_inducingSubgroup (P.componentPair_nilradical_map ▸
        Subgroup.mem_map_of_mem (H).subtype hn))
  · intro hs
    obtain ⟨z,hz,n,hn,he⟩ := P.exists_eq_mul_of_mem_inducingSubgroup hs
    rw [← P.componentPair_nilradical_map] at hn
    obtain ⟨b,hb,rfl⟩ := hn
    have he' : ((s * b⁻¹ : H) : G) = z := eq_mul_inv_of_mul_eq he |>.symm
    have hz' := (P.componentPair_levi (s * b⁻¹)).mpr (he' ▸ hz)
    simpa only [inv_mul_cancel_right] using P.componentPair.inducingSubgroup.mul_mem
      (P.componentPair.leviSubgroup_le_inducingSubgroup hz')
      (P.componentPair.nilradicalSubgroup_le_inducingSubgroup hb)

/-- Inclusion of the centralizer of the split part in the full centralizer. -/
def componentLeviInclusion : P.componentPair.leviSubgroup →* P.leviSubgroup where
  toFun z := ⟨z.val, (P.componentPair_levi _).mp z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem componentPair_zeroLevi_le (m : H) (hm : m ∈ P.componentPair.zeroLeviSubgroup) :
    (m : G) ∈ P.zeroLeviSubgroup := by
  refine ⟨(P.componentPair_levi _).mp hm.1, fun χ hχ => ?_⟩
  exact hm.2 (χ.comp P.componentLeviInclusion)
    (hχ.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))

theorem componentPair_splitCoord (z : P.componentPair.leviSubgroup) :
    P.splitCoord (P.componentLeviInclusion z) = P.componentPair.splitCoord z := by
  let m := P.componentPair.zeroLeviPart z
  have hm := P.componentPair_zeroLevi_le m.val m.property
  let u : P.leviSubgroup := ⟨m.val,hm.1⟩
  have he : P.componentLeviInclusion z = u * P.splitPartExp (P.componentPair.splitCoord z) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, ← P.componentPair_splitPartExp]
    exact congrArg (fun x : H => (x : G)) (P.componentPair.zeroLeviPart_mul_splitPartExp z).symm
  rw [he, P.splitCoord_mul_splitPartExp hm]

theorem componentPair_zeroLevi (m : H) :
    m ∈ P.componentPair.zeroLeviSubgroup ↔ (m : G) ∈ P.zeroLeviSubgroup := by
  refine ⟨P.componentPair_zeroLevi_le m, fun hm => ?_⟩
  let z : P.componentPair.leviSubgroup := ⟨m,(P.componentPair_levi _).mpr hm.1⟩
  have hz : P.componentPair.splitCoord z = 0 :=
    (P.componentPair_splitCoord z).symm.trans (P.splitCoord_of_mem hm)
  have he := P.componentPair.zeroLeviPart_mul_splitPartExp z
  rw [hz, splitPartExp_zero, Subgroup.coe_one, mul_one] at he
  change (z : H) ∈ P.componentPair.zeroLeviSubgroup
  exact he ▸ (P.componentPair.zeroLeviPart z).property

/-- The zero Levi in the identity component includes into the full zero Levi. -/
def componentZeroLeviInclusion : P.componentPair.zeroLeviSubgroup →* P.zeroLeviSubgroup where
  toFun m := ⟨m.val, (P.componentPair_zeroLevi _).mp m.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_componentZeroLeviInclusion : Continuous P.componentZeroLeviInclusion :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The inducing subgroup in the identity component includes into the full one. -/
def componentInducingInclusion : P.componentPair.inducingSubgroup →* P.inducingSubgroup where
  toFun s := ⟨s.val, (P.componentPair_inducing _).mp s.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem componentPair_inducingLevi (s : P.componentPair.inducingSubgroup) :
    P.inducingLevi (P.componentInducingInclusion s) =
      P.componentLeviInclusion (P.componentPair.inducingLevi s) := by
  obtain ⟨z,hz,n,hn,he⟩ := P.componentPair.exists_eq_mul_of_mem_inducingSubgroup s.property
  have hn' : (n : G) ∈ P.nilradicalSubgroup := P.componentPair_nilradical_map ▸
    Subgroup.mem_map_of_mem (H).subtype hn
  apply Subtype.ext
  exact (P.inducingLevi_eq ((P.componentPair_levi _).mp hz) hn' (congrArg Subtype.val he)).trans
    (congrArg (fun x : H => (x : G)) (P.componentPair.inducingLevi_eq hz hn he).symm)

theorem componentPair_zeroLeviPart (z : P.componentPair.leviSubgroup) :
    P.zeroLeviPart (P.componentLeviInclusion z) =
      P.componentZeroLeviInclusion (P.componentPair.zeroLeviPart z) := by
  apply Subtype.ext
  change _ = ((P.componentPair.zeroLeviPart z : H) : G)
  rw [coe_zeroLeviPart, coe_zeroLeviPart, P.componentPair_splitCoord]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, P.componentPair_splitPartExp]
  rfl

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- Every compact element is a product of a compact element in the identity
component and a compact element of the zero Levi. -/
theorem exists_identityCompact_mul_zeroLevi (hR : R.IsInnerType) (k : R.maximalCompact) :
    ∃ a : R.identityComponent.maximalCompact, ∃ m : R.maximalCompact,
      (m : G) ∈ P.zeroLeviSubgroup ∧ R.identityCompactInclusion a * m = k := by
  let := R.t2Space
  let U : Set R.maximalCompact := {b | (k : G) * (b : G)⁻¹ ∈ H}
  have ho : IsOpen U := R.isOpen_connectedComponentOfOne.preimage
    (continuous_const.mul continuous_subtype_val.inv)
  have hd := R.maximalCompactHaar.dense_of_ae (P.ae_compact_mem_range_oppositeCellMap hR)
  obtain ⟨b,⟨n,hn⟩,hb⟩ := hd.exists_mem_open ho ⟨k,show (k : G) * (k : G)⁻¹ ∈ H by simp⟩
  have hn' : (n : G) ∈ H := P.oppositePair.nilradicalSubgroup_le_component
    (P.coverNbar_id ▸ n.property)
  let g : H := ⟨(k : G) * (b : G)⁻¹ * n, (H).mul_mem hb hn'⟩
  obtain ⟨a,s,hs⟩ := P.componentPair.exists_compact_mul_inducing g
  let c := R.identityCompactInclusion a
  let m := c⁻¹ * k
  refine ⟨a,m,P.mem_zeroLeviSubgroup_of_mem_inducing m.property ?_,mul_inv_cancel_left c k⟩
  have hz : (n : G)⁻¹ * b ∈ P.inducingSubgroup := QuotientGroup.eq.mp hn
  have he : (c : G) * ((s : H) : G) = (k : G) * (b : G)⁻¹ * n := congrArg Subtype.val hs
  have hm : (m : G) = ((s : H) : G) * ((n : G)⁻¹ * b) := by
    change (c : G)⁻¹ * (k : G) = _
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, he]
    group
  rw [hm]
  exact P.inducingSubgroup.mul_mem ((P.componentPair_inducing _).mp s.property) hz

end ParabolicPair
end Langlands.RealReductive
