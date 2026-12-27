import Langlands.Endoscopy.Weighted.ToralDegreeComponents
import Langlands.Endoscopy.Weighted.ToralCorootClasses
import Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Identity components and the degree-zero lattice -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralMonodromy
open Nonstandard CentralProjection Multiplicative

variable {D : BasedDatum} {G : Type*} [Group G] (m : G →* D.datum.Aut)

/-- The geometric cocharacters of zero degree. -/
def degreeZero : AddSubgroup D.Y := (LinearMap.ker ((degree m).comp (project m))).toAddSubgroup

theorem mem_degreeZero (y : D.Y) : y ∈ degreeZero m ↔ degree m (project m y) = 0 := Iff.rfl

/-- Any intermediate lattice of relations giving only torsion classes has the same saturation. -/
theorem saturation_of_le_degreeZero (L : AddSubgroup D.Y)
    (hl : (LinearMap.ker (project m)).toAddSubgroup ≤ L) (hu : L ≤ degreeZero m) :
    latticeSaturation L = degreeZero m := by
  apply le_antisymm
  · rintro y ⟨n, hn, hy⟩
    have h := (mem_degreeZero m _).mp (hu hy)
    rw [map_nsmul, map_nsmul] at h
    exact (smul_eq_zero.mp h).resolve_left hn.ne'
  · intro y hy
    let z : LinearMap.ker (degree m) := ⟨project m y, hy⟩
    let := finite_ker_degree m
    refine ⟨addOrderOf z, addOrderOf_pos z, hl ?_⟩
    change project m (addOrderOf z • y) = 0
    rw [map_nsmul]
    exact congrArg Subtype.val (addOrderOf_nsmul_eq_zero z)

private theorem descends_iff {A : Type*} [AddCommGroup A] (p : D.Y →ₗ[ℤ] A)
    (hp : Function.Surjective p) (κ : DualTorus D) :
    κ ∈ latticeAnnihilator (LinearMap.ker p).toAddSubgroup ↔
      ∃ χ : Multiplicative A →* ℂˣ, ∀ y : D.Y, χ (ofAdd (p y)) = κ (ofAdd y) := by
  constructor
  · intro h
    have hk : LinearMap.ker p ≤ LinearMap.ker κ.toAdditiveRight.toIntLinearMap :=
      fun y hy => h (ofAdd y) hy
    let l := (LinearMap.ker p).liftQ κ.toAdditiveRight.toIntLinearMap hk
    let ψ := l.comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap
    refine ⟨ψ.toAddMonoidHom.toMultiplicativeLeft, fun y => ?_⟩
    change (l ((p.quotKerEquivOfSurjective hp).symm (p y))).toMul = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  · rintro ⟨χ, hχ⟩ y hy
    have h : p y.toAdd = 0 := hy
    rw [← ofAdd_toAdd y, ← hχ, h, ofAdd_zero, map_one]

theorem fixed_eq_annihilator : (originalSystem D m).fixed =
    latticeAnnihilator (LinearMap.ker (project m)).toAddSubgroup := by
  apply Subgroup.ext
  intro κ
  rw [descends_iff _ (project_surjective m)]
  constructor
  · intro h
    exact ⟨(characterEquiv m).symm ⟨κ, h⟩, fun _ => rfl⟩
  · rintro ⟨χ, hχ⟩
    have he : (characterEquiv m χ).val = κ := MonoidHom.ext fun y => hχ y.toAdd
    exact he ▸ (characterEquiv m χ).property

theorem dualNeutral_fixed : dualNeutral D (originalSystem D m).fixed =
    latticeAnnihilator (degreeZero m) := by
  rw [fixed_eq_annihilator, dualNeutral_latticeAnnihilator,
    saturation_of_le_degreeZero m _ le_rfl (by
      intro y hy
      rw [mem_degreeZero, show project m y = 0 from hy, map_zero])]

theorem fixedComponent_ker : (fixedComponent m).ker =
    (dualNeutral D (originalSystem D m).fixed).subgroupOf (originalSystem D m).fixed := by
  apply Subgroup.ext
  intro κ
  rw [MonoidHom.mem_ker, ← map_one (fixedComponent m),
    fixedComponent_eq_iff m (ker_degree m), dualNeutral_fixed]
  exact ⟨fun h y hy => h y.toAdd hy, fun h y hy => h (ofAdd y) hy⟩

theorem relIndex_dualNeutral_fixed :
    (dualNeutral D (originalSystem D m).fixed).relIndex (originalSystem D m).fixed =
      Nat.card (LinearMap.ker (degree m)) := by
  let := finite_ker_degree m
  rw [Subgroup.relIndex, ← fixedComponent_ker, Subgroup.index_eq_card]
  refine (Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective _
    (fixedComponent_surjective m)).trans (degreeDuality m)).toEquiv).trans ?_
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (LinearMap.ker (degree m))) ℂ

variable (S : Set D.I)

theorem center_eq_annihilator : (originalSystem D m).center S =
    latticeAnnihilator (LinearMap.ker (corootProject m S)).toAddSubgroup := by
  apply Subgroup.ext
  intro κ
  rw [descends_iff _ (corootProject_surjective m S)]
  constructor
  · intro h
    exact ⟨(centerEquiv m S).symm ⟨κ, h⟩, centerEquiv_symm_apply m S ⟨κ, h⟩⟩
  · rintro ⟨χ, hχ⟩
    have he : (centerEquiv m S χ).val = κ := MonoidHom.ext fun y => hχ y.toAdd
    exact he ▸ (centerEquiv m S χ).property

/-- Adding coroot relations of degree zero does not change the identity component. -/
theorem dualNeutral_center (hS : corootRelations m S ≤ LinearMap.ker (degree m)) :
    dualNeutral D ((originalSystem D m).center S) = dualNeutral D (originalSystem D m).fixed := by
  rw [center_eq_annihilator, dualNeutral_latticeAnnihilator, dualNeutral_fixed]
  congr 1
  apply saturation_of_le_degreeZero
  · intro y hy
    change (corootRelations m S).mkQ (project m y) = 0
    rw [show project m y = 0 from hy, map_zero]
  · intro y hy
    exact hS ((Submodule.Quotient.mk_eq_zero _).mp hy)

end Langlands.Endoscopy.Weighted.ToralMonodromy
