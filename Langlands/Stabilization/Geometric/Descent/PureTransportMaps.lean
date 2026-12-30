import Langlands.Stabilization.Geometric.Descent.PureTransport
import Langlands.Stabilization.Geometric.Descent.InvariantFormula

/-! # Comparing two pure forms over the scheme of changes of representatives -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.MW
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.PureFamily.Transport

universe u

variable {F : Type u} [Field F] [CharZero F] {A : Component F} {p q : Cochain A}
    (P : Transport p q)

/-- Reversing the comparison uses the same scheme with inverted coordinates. -/
def symm : Transport q p where
  X := P.X
  affine := P.affine
  smooth := P.smooth
  connected := P.connected
  coord a := (P.coord a).trans (Equiv.inv _)
  natural t a x := by
    change (P.coord (t ≫ a) (t ≫ x))⁻¹ = t ≫ (P.coord a x)⁻¹
    rw [P.natural, GrpObj.comp_inv]
  transition σ {_} a x := by
    change (P.coord a x)⁻¹ * (a ≫ q σ) = (a ≫ p σ) * (P.coord (a ≫ galArrow σ) x)⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, P.transition, mul_inv_cancel_right]

variable (C : PureChart A p) (D : PureChart A q)
    {T : Over (Spec (CommRingCat.of F))}

private def compare (a : T ⟶ barSpec F) (t : T ⟶ P.X) (x : T ⟶ C.B.G.X) :
    T ⟶ D.B.G.X :=
  D.e.symm.toFun a (MulAut.conj (A.project (P.coord a t)) (C.e.toFun a x))

private theorem compare_eq (a : T ⟶ barSpec F) (t : T ⟶ P.X) (x : T ⟶ C.B.G.X) :
    D.e.toFun a (P.compare C D a t x) =
      MulAut.conj (A.project (P.coord a t)) (C.e.toFun a x) :=
  (D.e.toFun a).apply_symm_apply _

private theorem compare_natural {T' : Over (Spec (CommRingCat.of F))} (u : T' ⟶ T)
    (a : T ⟶ barSpec F) (t : T ⟶ P.X) (x : T ⟶ C.B.G.X) :
    u ≫ P.compare C D a t x = P.compare C D (u ≫ a) (u ≫ t) (u ≫ x) := by
  unfold compare
  rw [P.natural, C.e.naturality, ← D.e.symm.naturality]
  simp only [MulAut.conj_apply, Component.project, Category.assoc, MonObj.comp_mul, GrpObj.comp_inv]

private theorem compare_invariant (σ : Field.absoluteGaloisGroup F)
    (a : T ⟶ barSpec F) (t : T ⟶ P.X) (x : T ⟶ C.B.G.X) :
    P.compare C D (a ≫ galArrow σ) t x = P.compare C D a t x := by
  apply (D.e.toFun a).injective
  rw [P.compare_eq C D a, D.inner σ a, P.compare_eq, C.inner σ a]
  have h := congrArg (fun z => A.project z) (P.transition σ a t)
  simp only [Component.project, MonObj.mul_comp] at h
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul]
  exact congrArg (fun z => MulAut.conj z (C.e.toFun (a ≫ galArrow σ) x)) h.symm

/-- The comparison on test schemes, prior to descent. -/
def formula : InvariantFormula (P.X ⨯ C.B.G.X) D.B.G.X where
  eval a z := P.compare C D a (z ≫ prod.fst) (z ≫ prod.snd)
  natural u a z := by rw [P.compare_natural, Category.assoc, Category.assoc]
  invariant σ {_} a z := P.compare_invariant C D σ a _ _

private theorem exists_map :
    ∃ f : P.X ⨯ C.B.G.X ⟶ D.B.G.X,
      ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
        (t : T ⟶ P.X) (x : T ⟶ C.B.G.X),
        D.e.toFun a (prod.lift t x ≫ f) =
          MulAut.conj (A.project (P.coord a t)) (C.e.toFun a x) := by
  let : IsAffine P.X.left := P.affine
  let : IsAffineHom C.B.G.X.hom := C.B.reductive.isAffineHom
  let : IsAffineHom D.B.G.X.hom := D.B.reductive.isAffineHom
  let : IsAffine D.B.G.X.left := isAffine_of_isAffineHom D.B.G.X.hom
  let : IsAffine (P.X ⨯ C.B.G.X).left :=
    IsAffine.of_isIso (Over.prodLeftIsoPullback P.X C.B.G.X).hom
  obtain ⟨f, hf⟩ := (P.formula C D).exists_hom
  refine ⟨f, fun {T} a t x => ?_⟩
  rw [hf a]
  simp only [formula, prod.lift_fst, prod.lift_snd]
  exact P.compare_eq C D a t x

/-- The comparison is a regular family over the ground field. -/
def map : P.X ⨯ C.B.G.X ⟶ D.B.G.X := (P.exists_map C D).choose

theorem map_apply (a : T ⟶ barSpec F) (t : T ⟶ P.X) (x : T ⟶ C.B.G.X) :
    D.e.toFun a (prod.lift t x ≫ P.map C D) =
      MulAut.conj (A.project (P.coord a t)) (C.e.toFun a x) :=
  (P.exists_map C D).choose_spec a t x

theorem symm_map_apply (a : T ⟶ barSpec F) (t : T ⟶ P.X) (x : T ⟶ D.B.G.X) :
    MulAut.conj (A.project (P.coord a t)) (C.e.toFun a (prod.lift t x ≫ P.symm.map D C)) =
      D.e.toFun a x := by
  refine (congrArg (MulAut.conj (A.project (P.coord a t))) (P.symm.map_apply D C a t x)).trans ?_
  change MulAut.conj _ (MulAut.conj (A.project (P.coord a t)⁻¹) (D.e.toFun a x)) = _
  simp only [Component.project, GrpObj.inv_comp, MulAut.conj_apply]
  group

end Langlands.Stabilization.Geometric.Descent.PureFamily.Transport
