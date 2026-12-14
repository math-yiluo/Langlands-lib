import Langlands.BaseChange.Unitary.BlockSimilitudePoints
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # Matrix coordinates on affine tests of block similitude groups -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary.AdjointPattern

open Shimura MatrixPattern GroupScheme Shimura.AlgebraInvolution.SchemeModel GroupScheme.Corepresented

variable {W : Type u} [Fintype W] [DecidableEq W] {bar : W → W} {n : ℕ}
  {R : Type u} [CommRing R] {E : W → Type u} [∀ w, CommRing (E w)]
  [∀ w, Algebra R (E w)] (p : AdjointPattern bar n)
  (c : ∀ w, E (bar w) →ₐ[R] E w)
  (hc : ∀ (x : ∀ w, E w) w, c w (c (bar w) (x (bar (bar w)))) = x w)
  {κ : W → Type u} [∀ w, Fintype (κ w)] (b : ∀ w, Module.Basis (κ w) R (E w))


/-- Matrix coordinates with entries in the actual test algebra tensored with the coefficients. -/
def affineMatrixPoints (S : CommAlgCat.{u} (CommRingCat.of R)) : (p.group c hc b).affinePoints S ≃*
    (p.adjoint (R := S) (E := fun w => S ⊗[R] E w) (baseChangePartnerConj bar c S)
      (baseChangePartnerConj_involutive bar c hc S)).similitudes :=
  (Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv (p.entryBasis b) (p.adjoint c hc) S).trans <|
    AlgebraInvolution.similitudesEquiv _ _ (piBaseChangeEquiv R E p.rel p.refl p.trans S)
      (piBaseChangeEquiv_antidiagonalPatternAdjoint bar c hc p.rel p.refl p.trans p.stable S)

theorem entry_change {S T : CommAlgCat.{u} (CommRingCat.of R)} (a : S ⟶ T) (x : S ⊗[R] p.algebra R E)
    (w : W) (i j : Fin n) :
    (piBaseChangeEquiv R E p.rel p.refl p.trans T
      (AlgebraInvolution.changeCoefficients a.hom x)).val w i j =
    AlgebraInvolution.changeCoefficients a.hom
      ((piBaseChangeEquiv R E p.rel p.refl p.trans S x).val w i j) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    rw [AlgebraInvolution.changeCoefficients_tmul, piBaseChangeEquiv_tmul_apply,
      piBaseChangeEquiv_tmul_apply]
    rfl
  | add x y hx hy =>
    simp only [map_add, Subalgebra.coe_add, Pi.add_apply, Matrix.add_apply, hx, hy]

variable {S : CommAlgCat.{u} (CommRingCat.of R)}
omit [DecidableEq W] in
private theorem section_map (x : (p.group c hc b).affinePoints S) :
    Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv (p.entryBasis b) (p.adjoint c hc) S x =
      (p.adjoint c hc).baseChangeMap (affineSectionsIso S).hom
        (Shimura.AlgebraInvolution.SchemeModel.pointsEquiv (p.entryBasis b) (p.adjoint c hc)
          ((algSpec (CommRingCat.of R)).obj (op S)) x) :=
  (map_affineSectionsIso_pointsEquiv (R := (CommRingCat.of R)) (p.adjoint c hc).similitudeFunctor
    ((p.adjoint c hc).similitudeCorepresentableBy (p.entryBasis b)) S x).symm

/-- Apply the section comparison to one matrix entry. -/
def entryEquiv (E : Type u) [CommRing E] [Algebra R E] (S : CommAlgCat.{u} (CommRingCat.of R)) :
    ((algΓ (CommRingCat.of R)).obj ((algSpec (CommRingCat.of R)).obj (op S))).unop ⊗[R] E ≃ₐ[R] S ⊗[R] E :=
  Algebra.TensorProduct.congr (affineSectionsAlgEquiv S) AlgEquiv.refl

set_option maxHeartbeats 600000 in
theorem affineMatrixPoints_entry (x : (p.group c hc b).affinePoints S) (w : W) (i j : Fin n) :
    (p.affineMatrixPoints c hc b S x).val.1.val.val w i j =
      entryEquiv (E w) S ((p.matrixPoints c hc b ((algSpec (CommRingCat.of R)).obj (op S)) x).val.1.val.val w i j) := by
  change (piBaseChangeEquiv R E p.rel p.refl p.trans S
    (Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv (p.entryBasis b) (p.adjoint c hc) S x).val.1.val).val w i j = _
  rw [section_map p c hc b x]
  exact p.entry_change (affineSectionsIso S).hom
    (Shimura.AlgebraInvolution.SchemeModel.pointsEquiv (p.entryBasis b) (p.adjoint c hc) ((algSpec (CommRingCat.of R)).obj (op S)) x).val.1.val w i j

theorem affineMatrixPoints_scalar (x : (p.group c hc b).affinePoints S) :
    (p.affineMatrixPoints c hc b S x).val.2.val =
      affineSectionsAlgEquiv S (p.matrixPoints c hc b ((algSpec (CommRingCat.of R)).obj (op S)) x).val.2.val := by
  change (Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv
    (p.entryBasis b) (p.adjoint c hc) S x).val.2.val = _
  rw [section_map p c hc b x]
  rfl

set_option maxHeartbeats 600000 in
theorem affineMatrixPoints_change {T : CommAlgCat.{u} (CommRingCat.of R)} (a : S ⟶ T)
    (x : (p.group c hc b).affinePoints S) (w : W) (i j : Fin n) :
    (p.affineMatrixPoints c hc b T ((p.group c hc b).affinePointMap a x)).val.1.val.val w i j =
      AlgebraInvolution.changeCoefficients a.hom
        ((p.affineMatrixPoints c hc b S x).val.1.val.val w i j) := by
  change (piBaseChangeEquiv R E p.rel p.refl p.trans T
    (Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv (p.entryBasis b) (p.adjoint c hc) T
      ((algSpec (CommRingCat.of R)).map a.op ≫ x)).val.1.val).val w i j = _
  rw [Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv_naturality]
  exact p.entry_change a
    (Shimura.AlgebraInvolution.SchemeModel.affinePointsEquiv (p.entryBasis b) (p.adjoint c hc) S x).val.1.val w i j

variable {p} {q : AdjointPattern bar n}

set_option maxHeartbeats 1000000 in
theorem affine_mem_range_inclusion (h : p ≤ q) (x : (q.group c hc b).affinePoints S) :
    x ∈ (SubgroupFunctor.range (inclusionHom c hc b h)).carrier _ ↔
      ∀ w i j, ¬p.rel w i j → (q.affineMatrixPoints c hc b S x).val.1.val.val w i j = 0 := by
  rw [mem_range_inclusionHom_iff]
  refine forall_congr' fun w => forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [affineMatrixPoints_entry, map_eq_zero_iff _ (entryEquiv (E w) S).injective]

variable (B : W → GeneralLinear.BlockShape n) (hB : ∀ w, B (bar w) = (B w).reverse)

set_option maxHeartbeats 1000000 in
theorem affine_mem_range_unitriangular (x : ((upper B hB).group c hc b).affinePoints S) :
    x ∈ (SubgroupFunctor.range (unitriangularHom B hB c hc b)).carrier _ ↔
      ((upper B hB).affineMatrixPoints c hc b S x).val.2 = 1 ∧
      ∀ w i, ((upper B hB).affineMatrixPoints c hc b S x).val.1.val.val w i i = 1 := by
  rw [mem_range_unitriangularHom_iff]
  refine and_congr ?_ (forall_congr' fun w => forall_congr' fun i => ?_)
  · rw [← Units.val_inj, ← Units.val_inj, affineMatrixPoints_scalar, Units.val_one,
      Units.val_one, map_eq_one_iff _ (affineSectionsAlgEquiv S).injective]
  · rw [affineMatrixPoints_entry, map_eq_one_iff _ (entryEquiv (E w) S).injective]

end Langlands.BaseChange.Unitary.AdjointPattern
