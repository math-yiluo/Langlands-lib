import Langlands.Representation.RealReductive.SubgroupVelocities
import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement
import Langlands.Representation.RealReductive.EllipticCartanStructure

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean
open scoped commutatorElement

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

variable [ConnectedSpace G]

/-- The commutator subgroup of a connected topological group is connected. -/
theorem connectedSpace_commutator : ConnectedSpace (commutator G) := by
  let D := commutator G
  let C := Subgroup.connectedComponentOfOne D
  have h : D ≤ C.map D.subtype := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    let f : G × G → D := fun p => ⟨⁅p.1, p.2⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩
    have hc : Continuous f := by
      unfold f
      simp only [commutatorElement_def]
      fun_prop
    have h1 : (1 : D) ∈ Set.range f := ⟨(1,1), Subtype.ext (by simp [f])⟩
    exact ⟨f (x,y), (isPreconnected_range hc).subset_connectedComponent h1 ⟨(x,y), rfl⟩, rfl⟩
  have he : connectedComponent (1 : D) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro d
    obtain ⟨e, he, hed⟩ := h d.2
    exact (show e = d from Subtype.ext hed) ▸ he
  apply connectedSpace_iff_univ.mpr
  rw [← he]
  exact isConnected_connectedComponent

include R in
theorem finite_center_commutator : Finite (Subgroup.center (commutator G)) := by
  have he : identityComponentDerivedSubgroup G = commutator G := by
    rw [identityComponentDerivedSubgroup, map_commutator_eq, Subgroup.range_subtype,
      connectedComponentOfOne_eq_top, commutator_def]
  rw [← he]
  exact R.finite_center_identityComponentDerivedSubgroup

/-- The adjoint action fixes every central Lie vector. -/
theorem adjoint_fixed_lieCenter (g : G) {X : R.lieAlgebra}
    (hX : X ∈ LieAlgebra.center ℝ R.lieAlgebra) : R.adjoint g X = X :=
  (R.adjoint_eq_self_iff_commute g X).mpr (R.commute_center_of_mem_connectedComponentOfOne
    (by rw [connectedComponentOfOne_eq_top]; trivial) hX)

/-- The Lie centre exponentiates into the connected centre. -/
theorem exp_lieCenter_mem {X : R.lieAlgebra} (hX : X ∈ LieAlgebra.center ℝ R.lieAlgebra) :
    R.exp X ∈ centreIdentityComponent G := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have hm (t : ℝ) : R.exp (t • X) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h := R.exp_adjoint_eq g (t • X)
    rw [map_smul, R.adjoint_fixed_lieCenter g hX] at h
    exact mul_inv_eq_iff_eq_mul.mp h.symm
  let f : ℝ → Subgroup.center G := fun t => ⟨_, hm t⟩
  have hc : Continuous f := (R.continuous_exp.comp
    (continuous_id.smul continuous_const)).subtype_mk _
  have h1 : (1 : Subgroup.center G) ∈ Set.range f := ⟨0, Subtype.ext (by simp [f])⟩
  exact ⟨f 1, (isPreconnected_range hc).subset_connectedComponent h1 ⟨1, rfl⟩, by simp [f]⟩

include R in
/-- Multiplication of the derived subgroup and connected centre is onto. -/
theorem surjective_derivedCentreMultiplication :
    Function.Surjective (derivedCentreMultiplication G) := by
  let H := (derivedCentreMultiplication G).range
  have hopen : IsOpen (H : Set G) := by
    apply R.isOpen_of_subgroupVelocities
    intro X
    obtain ⟨C, hC, Y, hY, rfl⟩ := R.exists_add_mem_center_mem_derived X
    apply Submodule.add_mem
    · refine ⟨fun t => R.exp (t • C), by simp, fun t => ?_, R.analyticAt_exp_smul_val C,
        R.hasDerivAt_toUnits_exp_smul C⟩
      exact ⟨(1, ⟨_, R.exp_lieCenter_mem ((LieAlgebra.center ℝ R.lieAlgebra).smul_mem t hC)⟩),
        by simp⟩
    · obtain ⟨f, hf, hm, ha, hd⟩ := R.derived_le_subgroupVelocities_commutator hY
      exact ⟨f, hf, fun t => ⟨(⟨_, hm t⟩, 1), by simp⟩, ha, hd⟩
  intro g
  exact IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen H hopen, hopen⟩ H.one_mem
    (isPreconnected_univ.subset_connectedComponent (Set.mem_univ (1 : G)) (Set.mem_univ g))

/-- The first coordinate of the covering kernel, valued in the derived centre. -/
def derivedCentreKernelProjection :
    (derivedCentreMultiplication G).ker →* Subgroup.center (commutator G) where
  toFun p := ⟨p.1.1, by
    have he : (p.1.1 : G) * (p.1.2 : G) = 1 := p.2
    have h : (p.1.1 : G) ∈ Subgroup.center G := by
      rw [eq_inv_of_mul_eq_one_left he]
      exact Subgroup.inv_mem _ (centreIdentityComponent_le_center p.1.2.property)
    exact Subgroup.mem_center_iff.mpr fun x => Subtype.ext (Subgroup.mem_center_iff.mp h x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [ConnectedSpace G] in
theorem derivedCentreKernelProjection_injective :
    Function.Injective (derivedCentreKernelProjection (G := G)) := by
  intro p q hpq
  have he : p.1.1 = q.1.1 := congrArg Subtype.val hpq
  apply Subtype.ext
  refine Prod.ext he (Subtype.ext ?_)
  have hp : (p.1.1 : G) * (p.1.2 : G) = 1 := p.2
  have hq : (q.1.1 : G) * (q.1.2 : G) = 1 := q.2
  rw [he] at hp
  exact mul_left_cancel (hp.trans hq.symm)

include R in
theorem finite_ker_derivedCentreMultiplication :
    ((derivedCentreMultiplication G).ker : Set (commutator G × centreIdentityComponent G)).Finite := by
  have := R.finite_center_commutator
  exact Set.finite_coe_iff.mp (Finite.of_injective _ derivedCentreKernelProjection_injective)

omit [ConnectedSpace G] in
theorem ker_derivedCentreMultiplication_le_center :
    (derivedCentreMultiplication G).ker ≤ Subgroup.center (commutator G × centreIdentityComponent G) := by
  intro p hp
  apply Subgroup.mem_center_iff.mpr
  intro x
  refine Prod.ext (Subgroup.mem_center_iff.mp (derivedCentreKernelProjection ⟨p, hp⟩).2 x.1) ?_
  exact Subtype.ext (Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center p.2.2) x.2)

/-- A connected group with finite centre has zero Lie centre. -/
theorem lieCenter_eq_bot_of_finite_center [Finite (Subgroup.center G)] :
    LieAlgebra.center ℝ R.lieAlgebra = ⊥ := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := R.t2Space
  rw [eq_bot_iff]
  intro X hX
  let f : ℝ → Subgroup.center G := fun t => ⟨R.exp (t • X), centreIdentityComponent_le_center
    (R.exp_lieCenter_mem ((LieAlgebra.center ℝ R.lieAlgebra).smul_mem t hX))⟩
  have hc : Continuous f := (R.continuous_exp.comp
    (continuous_id.smul continuous_const)).subtype_mk _
  have he (t : ℝ) : R.exp (t • X) = 1 := by
    have ht : f t = f 0 := (isPreconnected_range hc).subsingleton
      (Set.mem_range_self t) (Set.mem_range_self 0)
    simpa [f] using congrArg Subtype.val ht
  have hd := R.hasDerivAt_toUnits_exp_smul X
  simp only [he, map_one, Units.val_one] at hd
  exact Subtype.ext (hd.unique (hasDerivAt_const _ _))

include R in
/-- In particular, a connected linear real reductive group with finite centre is perfect. -/
theorem commutator_eq_top_of_finite_center [Finite (Subgroup.center G)] : commutator G = ⊤ := by
  have hopen : IsOpen (commutator G : Set G) := by
    apply R.isOpen_of_subgroupVelocities
    intro X
    obtain ⟨C, hC, Y, hY, rfl⟩ := R.exists_add_mem_center_mem_derived X
    rw [R.lieCenter_eq_bot_of_finite_center] at hC
    rw [show C = 0 from hC, zero_add]
    exact R.derived_le_subgroupVelocities_commutator hY
  rw [eq_top_iff]
  intro g _
  exact IsClopen.connectedComponent_subset ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
    (commutator G).one_mem
    (isPreconnected_univ.subset_connectedComponent (Set.mem_univ (1 : G)) (Set.mem_univ g))

end Langlands.RealReductive.RealReductiveGroup
