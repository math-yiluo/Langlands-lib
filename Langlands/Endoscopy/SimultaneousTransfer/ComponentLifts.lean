import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.Endoscopy.SimultaneousTransfer.RowSeparation
import Langlands.Endoscopy.Weighted.DescendedTorusPairing
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.IsPrimePow

noncomputable section
open CategoryTheory AlgebraicGeometry Representation Multiplicative
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality Weighted
open scoped PointInstances

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

private theorem mem_of_primary {A : Type v} [CommGroup A] [Finite A] (S : Subgroup A)
    (h : ∀ x : A, IsPrimePow (orderOf x) → x ∈ S) (x : A) : x ∈ S := by
  let f := QuotientGroup.mk' S
  by_contra hx
  have hn : f x ≠ 1 := mt (QuotientGroup.eq_one_iff x).mp hx
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn)
  have h0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
  have he : orderOf (x ^ (ordCompl[p] (orderOf x))) = ordProj[p] (orderOf x) :=
    orderOf_pow_orderOf_div h0 (Nat.ordProj_dvd _ _)
  have hm := h (x ^ (ordCompl[p] (orderOf x))) ((isPrimePow_nat_iff _).mpr
    ⟨p, _, hp, hp.factorization_pos_of_dvd h0 (hd.trans (orderOf_map_dvd f x)), he.symm⟩)
  apply Nat.not_dvd_ordCompl hp h0
  refine hd.trans (orderOf_dvd_of_pow_eq_one ?_)
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hm

section Lattice
open private LocalDuality.torsion_retraction LocalDuality.pullCharacter
  LocalDuality.onCoinvariants_pull from Langlands.Endoscopy.LocalDuality.ComponentsProof
variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] [Module.Finite ℤ M]
  (ρ : Representation ℤ Γ M)

private theorem lift_exists : ∃ l : LocalDuality.Components ρ →* fixedDual ρ,
    ∀ a, component ρ (l a) = a := by
  have : Module.Finite ℤ (Coinvariants ρ) := Coinvariants.instFinite ρ
  obtain ⟨r, hr⟩ := LocalDuality.torsion_retraction (Coinvariants ρ)
  obtain ⟨e, he⟩ := (componentDuality ρ).2.2
  let l : LocalDuality.Components ρ →* fixedDual ρ := {
    toFun := fun a => LocalDuality.pullCharacter ρ ((e a).comp r.toAddMonoidHom.toMultiplicative)
    map_one' := by rw [map_one]; rfl
    map_mul' := fun x y => by rw [map_mul]; rfl }
  refine ⟨l, fun a => e.injective ?_⟩
  rw [he]
  apply MonoidHom.ext
  intro x
  change onCoinvariants ρ (LocalDuality.pullCharacter ρ
    ((e a).comp r.toAddMonoidHom.toMultiplicative)) (ofAdd x.toAdd.val) = e a x
  rw [LocalDuality.onCoinvariants_pull]
  exact congrArg (fun t => e a (ofAdd t)) (hr x.toAdd)

/-- A multiplicative choice of representatives of the components of the fixed dual group. -/
def componentLift : LocalDuality.Components ρ →* fixedDual ρ := (lift_exists ρ).choose

theorem component_lift (a : LocalDuality.Components ρ) : component ρ (componentLift ρ a) = a :=
  (lift_exists ρ).choose_spec a

theorem orderOf_lift (a : LocalDuality.Components ρ) : orderOf (componentLift ρ a) = orderOf a :=
  orderOf_injective (componentLift ρ) (Function.LeftInverse.injective (component_lift ρ)) a

/-- One representative for each component of nontrivial prime-power order. -/
def primaryLifts : Set (fixedDual ρ) :=
  componentLift ρ '' {a : LocalDuality.Components ρ | IsPrimePow (orderOf a)}

theorem primaryLifts_finite : (primaryLifts ρ).Finite := by
  have := (componentDuality ρ).2.1
  exact (Set.toFinite {a : LocalDuality.Components ρ | IsPrimePow (orderOf a)}).image (componentLift ρ)

theorem primaryLifts_order {s : fixedDual ρ} (h : s ∈ primaryLifts ρ) :
    IsPrimePow (orderOf s) ∧ orderOf (component ρ s) = orderOf s := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [component_lift, orderOf_lift]
  exact ⟨ha, rfl⟩

theorem component_mem_of_primaryLifts (S : Subgroup (LocalDuality.Components ρ))
    (h : ∀ s ∈ primaryLifts ρ, component ρ s ∈ S) (a : LocalDuality.Components ρ) : a ∈ S := by
  have := (componentDuality ρ).2.1
  apply mem_of_primary S _ a
  intro b hb
  simpa only [component_lift] using h (componentLift ρ b) ⟨b, hb, rfl⟩

end Lattice

variable {F : Type u} [Field F] [CharZero F]
local notation "K" => AlgebraicClosure F

section Torus
variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
local notation "ρ" => torusAction F K T

private theorem lattice_fg (hT : IsTorus T.toGrp) : Module.Finite ℤ
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :=
  (IsSplitTorus.free_finite_cocharacterLattice
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT)).2

/-- A finite test set in the fixed dual of the torus. -/
def dualTests (hT : IsTorus T.toGrp) : Set (fixedDual ρ) :=
  let := lattice_fg T hT
  primaryLifts ρ

include hT in
theorem dualTests_finite : (dualTests T hT).Finite := by
  let := lattice_fg T hT
  exact primaryLifts_finite ρ

theorem dualTests_order {s : fixedDual ρ} (h : s ∈ dualTests T hT) :
    IsPrimePow (orderOf s) ∧ orderOf (component ρ s) = orderOf s := by
  let := lattice_fg T hT
  exact primaryLifts_order ρ h

end Torus

namespace LocalFamily.RowSet
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α}
  (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus)

theorem torusShifts_of_tests (h : ∀ s ∈ dualTests E.T E.maximal.1,
    U.Allows ((descendedTate F K E.T E.maximal.1 s).comp (torusH1Map F K E.j))) :
    U.TorusShifts E := by
  let := lattice_fg E.T E.maximal.1
  let e := (torusDuality F K E.T E.maximal.1).1.2.2.2.exists.choose
  let S := U.shifts.comap ((MonoidHom.compHom' (torusH1Map F K E.j)).comp e.toMonoidHom)
  intro s b hb
  have hs : U.Allows ((descendedTate F K E.T E.maximal.1 s).comp (torusH1Map F K E.j)) :=
    component_mem_of_primaryLifts (torusAction F K E.T) S h (component _ s)
  obtain ⟨r, hr, hc⟩ := hs b hb
  refine ⟨r, hr, fun q hq a ha v hv => ?_⟩
  have he := hc q hq a ha
  rw [MonoidHom.comp_apply, (descendedTate_eq_iff F K E.T E.maximal.1 s _ v).mpr hv] at he
  exact he

end LocalFamily.RowSet
end Langlands.Endoscopy.SimultaneousTransfer
