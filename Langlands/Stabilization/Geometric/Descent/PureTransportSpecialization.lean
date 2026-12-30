import Langlands.Stabilization.Geometric.Descent.PureTransportLocal

/-! # Specialization of regular comparison maps at a common local component -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.MW Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily

universe u

variable {F K : Type u} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  {A B : Component F} {E : Component K}
  {p q : Cochain A} {r : Cochain (baseComponent A K)} {c : ClosureMap F K}

local notation "bFK" => algebraBaseMap F K
local notation "ptsFK" => baseChangePointsEquiv bFK

/-- Identify the coefficient points with the points of the local group. -/
def coefficientEquiv (l : ComponentLocalization B E) :
    B.G.affinePoints (CommAlgCat.of F K) ≃* E.points :=
  (baseChangeCoeffEquiv F K B.G).symm.trans (rationalPoints.mapEquiv l.iso)

private def barArrow (K : Type u) [Field K] :
    barSpec K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) :=
  Over.homMk (barSpec K).hom (Category.comp_id _)

private theorem forget_coefficient (l : ComponentLocalization B E)
    (x : B.G.affinePoints (CommAlgCat.of F K)) :
    l.forget (barArrow K ≫ coefficientEquiv l x) = scalarArrow F K ≫ x := by
  let y := (baseChangeCoeffEquiv F K B.G).symm x
  have hy : baseChangeCoeffEquiv F K B.G y = x := MulEquiv.apply_symm_apply _ _
  have hz : coefficientEquiv l x ≫ l.iso.inv.hom.hom = y := by
    change (y ≫ l.iso.hom.hom.hom) ≫ l.iso.inv.hom.hom = y
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [ComponentLocalization.forget, Category.assoc, hz]
  have h := congrArg Over.Hom.left hy
  rw [baseChangeCoeffEquiv_left] at h
  apply Over.OverMorphism.ext
  change ((barSpec K).hom ≫ y.left) ≫ pullback.fst B.G.X.hom bFK = (barSpec K).hom ≫ x.left
  rw [Category.assoc]
  exact congrArg ((barSpec K).hom ≫ ·) h

private def readPoint (M : PureChart (baseComponent A K) r)
    (x : M.B.points) :
    (Over.map bFK).obj (barSpec K) ⟶ A.G.X :=
  ptsFK A.G (barSpec K) (M.e.toFun (𝟙 _) (barArrow K ≫ x))

private theorem readPoint_injective (M : PureChart (baseComponent A K) r) :
    Function.Injective (readPoint M) := by
  intro x y h
  have he := (M.e.toFun (𝟙 _)).injective ((ptsFK A.G (barSpec K)).injective h)
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc K (AlgebraicClosure K)
  have : Epi (barArrow K).left :=
    Flat.epi_of_flat_of_surjective (algebraBaseMap K (AlgebraicClosure K))
  exact Over.OverMorphism.ext ((cancel_epi (barArrow K).left).mp (congrArg Over.Hom.left he))

private theorem readPoint_coefficient (C : PureChart A p) (M : PureChart (baseComponent A K) r)
    {l : ComponentLocalization C.B M.B} (h : Compares c C M l)
    (x : C.B.G.affinePoints (CommAlgCat.of F K)) :
    readPoint M (coefficientEquiv l x) =
      C.e.toFun c.embed (scalarArrow F K ≫ x) := by
  unfold readPoint
  rw [h, forget_coefficient, ClosureMap.test, CategoryTheory.Functor.map_id, Category.id_comp]

namespace Transport.Lift

variable {P : Transport p q} {t : RingPoint F P.X K} (u : Lift c P t)
  (C : PureChart A p) (D : PureChart A q) (M : PureChart (baseComponent A K) r)
  {l : ComponentLocalization C.B M.B} {m : ComponentLocalization D.B M.B}

private theorem readPoint_adjust (h : Compares c (adjustChart C u.change) M l)
    (x : C.B.G.affinePoints (CommAlgCat.of F K)) :
    readPoint M (coefficientEquiv l x) =
      MulAut.conj (A.project (P.coord c.embed (scalarArrow F K ≫ t)))
        (C.e.toFun c.embed (scalarArrow F K ≫ x)) := by
  rw [u.coord]
  exact readPoint_coefficient (adjustChart C u.change) M h x

theorem map_coefficient (h : Compares c (adjustChart C u.change) M l) (h' : Compares c D M m)
    (x : C.B.G.affinePoints (CommAlgCat.of F K)) :
    coefficientEquiv m (prod.lift t x ≫ P.map C D) = coefficientEquiv l x := by
  apply readPoint_injective M
  rw [readPoint_coefficient D M h', u.readPoint_adjust C M h]
  rw [← Category.assoc, prod.comp_lift, P.map_apply]

theorem symm_map_coefficient (h : Compares c (adjustChart C u.change) M l)
    (h' : Compares c D M m) (x : D.B.G.affinePoints (CommAlgCat.of F K)) :
    coefficientEquiv l (prod.lift t x ≫ P.symm.map D C) = coefficientEquiv m x := by
  apply readPoint_injective M
  rw [readPoint_coefficient D M h', u.readPoint_adjust C M h]
  rw [← Category.assoc, prod.comp_lift]
  exact P.symm_map_apply C D c.embed _ _

end Transport.Lift
end Langlands.Stabilization.Geometric.Descent.PureFamily
