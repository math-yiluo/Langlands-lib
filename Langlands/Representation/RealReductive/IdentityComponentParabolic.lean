import Langlands.Representation.RealReductive.CuspidalCartanMoment
import Langlands.Representation.RealReductive.IdentityComponentTestFunction

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G

namespace RealReductiveGroup

variable (P : ParabolicPair R.identityComponent)

/-- The same split subspace and regular element taken in the full group. -/
def ambientParabolicPair : ParabolicPair R where
  splitPart := P.splitPart
  splitPart_le := by rw [← R.identityComponent_lieAlgebra]; exact P.splitPart_le
  dagger_eq := P.dagger_eq
  commute := P.commute
  mem_splitPart := by rw [← R.identityComponent_lieAlgebra]; exact P.mem_splitPart
  regular := P.regular
  regular_mem := P.regular_mem
  regular_spec := by rw [← R.identityComponent_lieAlgebra]; exact P.regular_spec

local notation "Q" => ambientParabolicPair R P

theorem ambientParabolicPair_rootSpace (α : Module.Dual ℝ P.splitPart) :
    (Q).rootSpace α = P.rootSpace α := by
  unfold ParabolicPair.rootSpace
  rw [R.identityComponent_lieAlgebra]
  rfl

theorem ambientParabolicPair_nilradical : (Q).nilradical = P.nilradical := by
  have h : (Q).positiveRoots = P.positiveRoots := by
    ext α
    change ((α ≠ 0 ∧ (Q).rootSpace α ≠ ⊥) ∧ 0 < α P.regularElement) ↔ _
    rw [R.ambientParabolicPair_rootSpace P α]
    rfl
  unfold ParabolicPair.nilradical
  rw [h]
  exact iSup_congr fun α => iSup_congr fun _ => R.ambientParabolicPair_rootSpace P α

theorem map_identityComponent_nilradicalSubgroup :
    P.nilradicalSubgroup.map (H).subtype = (Q).nilradicalSubgroup := by
  unfold ParabolicPair.nilradicalSubgroup
  rw [MonoidHom.map_closure, R.ambientParabolicPair_nilradical]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨R.identityComponentLieEquiv X, hX, (R.identityComponent_exp_coe X).symm⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨X, rfl⟩ := R.identityComponentLieEquiv.surjective X
    exact ⟨_, ⟨X, hX, rfl⟩, R.identityComponent_exp_coe X⟩

/-- The inclusion of the identity component identifies the nilradical groups. -/
def identityComponentNilradicalEquiv : P.nilradicalSubgroup ≃ₜ* (Q).nilradicalSubgroup := by
  let e : P.nilradicalSubgroup →* (Q).nilradicalSubgroup :=
    ((H).subtype.comp P.nilradicalSubgroup.subtype).codRestrict _ (fun n => by
      rw [← R.map_identityComponent_nilradicalSubgroup]
      exact ⟨n, n.property, rfl⟩)
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (Q).nilradicalSubgroup => (z : G)) h)), ?_⟩
    rintro ⟨n, hn⟩
    rw [← R.map_identityComponent_nilradicalSubgroup] at hn
    obtain ⟨m, hm, he⟩ := hn
    exact ⟨⟨m, hm⟩, Subtype.ext he⟩
  let b := MulEquiv.ofBijective e he
  refine { b with
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ?_ }
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  exact continuous_subtype_val.congr fun n => (congrArg Subtype.val (b.apply_symm_apply n)).symm

theorem coe_identityComponentNilradicalEquiv (n : P.nilradicalSubgroup) :
    (R.identityComponentNilradicalEquiv P n : G) = ((n : H) : G) := rfl

variable {R} in
theorem IsFullGroupCuspForm.identityComponent_constantTerm {f : G → ℂ}
    (hf : R.IsFullGroupCuspForm f) (hP : P.nilradical ≠ ⊥) (x y : H)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (ν : Measure P.nilradicalSubgroup) (hν : ν.IsHaarMeasure) :
    Integrable (fun n : P.nilradicalSubgroup => f ((x * (n : H) * y : H) : G)) ν ∧
      (∫ n : P.nilradicalSubgroup, f ((x * (n : H) * y : H) : G) ∂ν) = 0 := by
  borelize ↥(Q).nilradicalSubgroup
  let e := R.identityComponentNilradicalEquiv P
  obtain ⟨hi, hz⟩ := hf.2.2 (Q) (by rwa [R.ambientParabolicPair_nilradical]) x y
    (ν.map e) (e.isHaarMeasure_map ν)
  have he : Measurable e := e.continuous.measurable
  exact ⟨hi.comp_measurable he, (integral_map he.aemeasurable hi.aestronglyMeasurable).symm.trans hz⟩

end RealReductiveGroup

end Langlands.RealReductive
