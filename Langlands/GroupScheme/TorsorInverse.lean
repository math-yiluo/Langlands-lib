import Langlands.GroupScheme.TrivialTorsor
import Langlands.GroupScheme.TorsorProductMaps

/-! # Inversion and evaluation for torsors under a commutative group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {H : GroupScheme S} (P : FppfTorsor H)

/-- The unique group element taking one point of a torsor to another. -/
def difference {T : Over S} (p r : T ⟶ P.X) : T ⟶ H.X :=
  (P.simplyTransitive p r).exists.choose

theorem difference_smul {T : Over S} (p r : T ⟶ P.X) : P.difference p r • p = r :=
  (P.simplyTransitive p r).exists.choose_spec

theorem difference_eq {T : Over S} {p r : T ⟶ P.X} {g : T ⟶ H.X} (h : g • p = r) :
    P.difference p r = g := (P.simplyTransitive p r).unique (P.difference_smul p r) h

theorem comp_difference {T U : Over S} (t : T ⟶ U) (p r : U ⟶ P.X) :
    t ≫ P.difference p r = P.difference (t ≫ p) (t ≫ r) := by
  symm
  apply P.difference_eq
  rw [← ModObj.comp_smul, P.difference_smul]

theorem difference_smul_right {T : Over S} (h : T ⟶ H.X) (p r : T ⟶ P.X) :
    P.difference p (h • r) = h * P.difference p r := by
  apply P.difference_eq
  rw [mul_smul, P.difference_smul]

variable [IsCommMonObj H.X]

theorem difference_inv_smul_left {T : Over S} (h : T ⟶ H.X) (p r : T ⟶ P.X) :
    P.difference (h⁻¹ • p) r = h * P.difference p r := by
  apply P.difference_eq
  rw [mul_comm, mul_smul, smul_inv_smul, P.difference_smul]

/-- Invert the action on the same scheme. -/
def inverse : FppfTorsor H where
  X := P.X
  action := P.inverseAction
  flat := P.flat
  lfp := P.lfp
  surjective := P.surjective
  isIso_leftSMul := by
    let := P.inverseAction
    apply ModObj.isIso_leftSMul_iff.mpr
    intro T p r
    simp only [P.inverseAction_smul]
    obtain ⟨g, hg, hu⟩ := P.simplyTransitive p r
    exact ⟨g⁻¹, by simpa only [inv_inv] using hg, fun h hh => inv_eq_iff_eq_inv.mp (hu _ hh)⟩

theorem inverse_smul {T : Over S} (h : T ⟶ H.X) (p : T ⟶ P.inverse.X) :
    (h • p : T ⟶ P.inverse.X) = h⁻¹ • (show T ⟶ P.X from p) :=
  P.inverseAction_smul h p

variable [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (D : ContractedProduct P.inverse P)

/-- Evaluation on pairs of representatives gives the difference map. -/
theorem exists_evaluation : ∃! f : D.Q ⟶ trivial H, ∀ {T : Over S} (p r : T ⟶ P.X),
    lift p r ≫ D.q ≫ f.iso.hom = P.difference p r := by
  refine D.existsUnique_hom (trivial H) (fun p r => P.difference p r) ?_ ?_ ?_
  · exact fun t p r => P.comp_difference t p r
  · intro T h p r
    change P.difference (h • p : T ⟶ P.inverse.X) r = h * P.difference p r
    rw [P.inverse_smul]
    exact P.difference_inv_smul_left h p r
  · exact fun h p r => P.difference_smul_right h p r

/-- The canonical trivialization of the inverse times the original torsor. -/
def evaluation : D.Q ⟶ trivial H := (P.exists_evaluation D).exists.choose

@[reassoc] theorem lift_evaluation {T : Over S} (p r : T ⟶ P.X) :
    lift p r ≫ D.q ≫ (P.evaluation D).iso.hom = P.difference p r :=
  (P.exists_evaluation D).exists.choose_spec p r

end Langlands.GroupScheme.FppfTorsor
