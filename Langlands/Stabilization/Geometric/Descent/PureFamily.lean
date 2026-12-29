import Langlands.Stabilization.Geometric.Descent.PureFamilyChart
import Langlands.Stabilization.Geometric.Descent.CentralQuotientFamily
import Langlands.Endoscopy.MW.PureFrameProof

/-! # Pointed families of pure inner forms -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.MW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F : Type u} [Field F] [CharZero F]

abbrev Cochain (A : Component F) :=
  Field.absoluteGaloisGroup F → (barSpec F ⟶ A.sc.X)

variable {A : Component F} {I : Type}

theorem neutral_cocycle (A : Component F) : Frame.IsCocycle A (fun _ => 1) :=
  ⟨IsLocallyConstant.const _, fun _ _ => by rw [MonObj.comp_one, one_mul]⟩

/-- The original component, with the identity chart and constant cocycle. -/
def neutralChart (A : Component F) : PureChart A (fun _ => 1) where
  B := A
  e := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  s := ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩
  lift _ _ := rfl
  inner σ {_} a x := by
    change x = MulAut.conj (A.project (a ≫ (1 : barSpec F ⟶ A.sc.X))) x
    rw [MonObj.comp_one, Component.project, MonObj.one_comp, MulAut.conj_apply,
      one_mul, inv_one, mul_one]
  innerSC σ {_} a x := by
    change x = MulAut.conj (a ≫ (1 : barSpec F ⟶ A.sc.X)) x
    rw [MonObj.comp_one, MulAut.conj_apply, one_mul, inv_one, mul_one]

/-- A complete choice of representatives, indexed with the neutral class distinguished. -/
structure Representatives (A : Component F) (I : Type) where
  base : I
  p : I → Cochain A
  neutral : p base = fun _ => 1
  cocycle : ∀ i, Frame.IsCocycle A (p i)
  enumerate : ∀ q, Frame.IsCocycle A q → ∃! i, Frame.SameImage A q (p i)

namespace Representatives

variable (R : Representatives A I)

/-- At the neutral class the component is equal to the original one. -/
theorem charts (hA : IsDerivedSubgroup (A.π ≫ A.d)) (hπ : IsIso A.π) :
    ∃ C : ∀ i, PureChart A (R.p i), (C R.base).B = A ∧ ∀ i, IsIso (C i).B.π := by
  have h (i : I) : ∃ D : PureChart A (R.p i), (i = R.base → D.B = A) ∧ IsIso D.B.π := by
    by_cases hi : i = R.base
    · subst i
      rw [R.neutral]
      exact ⟨neutralChart A, fun _ => rfl, hπ⟩
    · obtain ⟨D, hD⟩ := exists_chart hA (R.p i) (R.cocycle i)
      exact ⟨D, fun e => (hi e).elim, hD⟩
  choose C hC using h
  exact ⟨C, (hC R.base).1 rfl, fun i => (hC i).2⟩

theorem frame_refl {B : I → Component F} (f : Frame B) : f.Equivalent f := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro i j T a x
    rw [MonObj.comp_one, Component.project, MonObj.one_comp, MulAut.conj_apply,
      one_mul, inv_one, mul_one]
  · intro i j σ
    rw [MonObj.comp_one, one_mul, inv_one, mul_one]

variable [Finite I] (C : ∀ i, PureChart A (R.p i))

/-- The whole class of frames determined by the chosen pure charts. -/
def family : KFamily F where
  Index := I
  nonempty := ⟨R.base⟩
  finite := inferInstance
  component i := (C i).B
  frames := {f | (PureChart.frame R.cocycle C).Equivalent f}
  isClass := ⟨_, frame_refl (PureChart.frame R.cocycle C), fun _ => Iff.rfl⟩
  isK := fun _ h => isK_of_equivalent h (PureChart.frame_isK R.cocycle C R.enumerate)

theorem frame_mem : PureChart.frame R.cocycle C ∈ (R.family C).frames :=
  frame_refl _

theorem exists_family (hA : IsDerivedSubgroup (A.π ≫ A.d)) (hπ : IsIso A.π) :
    ∃ C : ∀ i, PureChart A (R.p i),
      (R.family C).component R.base = A ∧ ∀ i, IsIso ((R.family C).component i).π :=
  R.charts hA hπ

end Representatives

end Langlands.Stabilization.Geometric.Descent.PureFamily
