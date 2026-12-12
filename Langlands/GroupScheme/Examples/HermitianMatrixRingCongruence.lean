import Langlands.GroupScheme.Examples.HermitianMatrixRingModel
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.IntegralModel.CongruenceTower
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Congruence of sections of a Hermitian matrix model -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.HermitianMatrix

open SU3Root

section Coefficients

variable {A B : Type*} [CommRing A] [CommRing B]
  {n : Type} [Fintype n] [DecidableEq n] {c : RingInvolution A} {d : RingInvolution B}

/-- An involution-compatible ring equivalence transports determinant-one isometries. -/
def coefficientEquiv (e : A ≃+* B) (he : ∀ a, e (c.bar a) = d.bar (e a)) (H : Form c n) :
    specialUnitarySubgroup H ≃* specialUnitarySubgroup (H.map e.toRingHom he) := by
  have he' (b : B) : e.symm (d.bar b) = c.bar (e.symm b) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  let f := coefficientMap e.toRingHom he (H := H) (J := H.map e.toRingHom he) rfl
  refine
    { f with
      invFun := coefficientMap e.symm.toRingHom he' (by
        ext i j
        exact e.symm_apply_apply _)
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact e.symm_apply_apply _
  · intro x
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact e.apply_symm_apply _

end Coefficients

namespace RingModel

open Langlands.AlgebraicGeometry.PointTopology

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]
  {n : Type} [Fintype n] [DecidableEq n]
  {c : S ≃ₐ[R] S} (hc : Function.Involutive c) (H : Form (coefficientInvolution hc) n)

omit [Module.Finite R S] [Module.Projective R S] in
private theorem tensorRid_bar (x : S ⊗[R] R) :
    Algebra.TensorProduct.rid R S S ((tensorInvolution hc (CommAlgCat.of R R)).bar x) =
      c (Algebra.TensorProduct.rid R S S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s r =>
    change r • c s = c (r • s)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, c.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module.Finite R S] [Module.Projective R S] in
private theorem tensorForm_map_tensorRid :
    (tensorForm hc H (CommAlgCat.of R R)).map (d := coefficientInvolution hc)
        (Algebra.TensorProduct.rid R S S).toRingEquiv.toRingHom (tensorRid_bar hc) = H := by
  apply Form.ext
  apply Units.ext
  ext i j
  exact (Algebra.TensorProduct.rid R S S).commutes _

/-- Rational sections over the original base are determinant-one isometries over `S`. -/
def integralMatrixEquiv :
    rationalPoints (groupScheme hc H) ≃* specialUnitarySubgroup H :=
  let G := groupScheme hc H
  ((G.points.mapIso (ringTestSelfIso R).op).groupIsoToMulEquiv.trans
    (affinePointsEquiv hc H (CommAlgCat.of R R))).trans
      ((coefficientEquiv (Algebra.TensorProduct.rid R S S).toRingEquiv (tensorRid_bar hc)
        (tensorForm hc H (CommAlgCat.of R R))).trans
        (MulEquiv.subgroupCongr (congrArg specialUnitarySubgroup (tensorForm_map_tensorRid hc H))))

/-- Points over the base of a pullback are determinant-one isometries over the tensor
coefficient ring. -/
def baseChangeMatrixEquiv (T : Type u) [CommRing T] [Algebra R T] :
    rationalPoints ((baseChange (Spec.algebraMap R T)).obj (groupScheme hc H)) ≃*
      specialUnitarySubgroup (tensorForm hc H (CommAlgCat.of R T)) :=
  (baseChangeBasePointsEquiv (Spec.algebraMap R T) (groupScheme hc H)).trans
    (affinePointsEquiv hc H (CommAlgCat.of R T))

omit [Module.Finite R S] [Module.Projective R S] in
private theorem tensorMap_ofId (T : Type u) [CommRing T] [Algebra R T] :
    tensorMap (S := S) (CommAlgCat.ofHom (Algebra.ofId R T)) =
      (algebraMap S (S ⊗[R] T)).comp (Algebra.TensorProduct.rid R S S).toRingEquiv.toRingHom := by
  apply RingHom.ext
  intro x
  obtain ⟨s, rfl⟩ := (Algebra.TensorProduct.rid R S S).symm.surjective x
  change tensorMap (S := S) (CommAlgCat.ofHom (Algebra.ofId R T))
      ((Algebra.TensorProduct.rid R S S).symm s) =
    algebraMap S (S ⊗[R] T) (Algebra.TensorProduct.rid R S S
      ((Algebra.TensorProduct.rid R S S).symm s))
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.rid_symm_apply]
  change s ⊗ₜ[R] (algebraMap R T) 1 = s ⊗ₜ[R] 1
  rw [map_one]

/-- Base change of a section maps its matrix entries along the coefficient algebra map. -/
theorem baseChangeMatrixEquiv_sectionHom (T : Type u) [CommRing T] [Algebra R T]
    (x : rationalPoints (groupScheme hc H)) :
    ((baseChangeMatrixEquiv hc H T
      (baseChangeSectionHom (Spec.algebraMap R T) (groupScheme hc H) x)).1 :
      Matrix n n (S ⊗[R] T)) =
    ((integralMatrixEquiv hc H x).1 : Matrix n n S).map (algebraMap S (S ⊗[R] T)) := by
  let G := groupScheme hc H
  let xR : G.affinePoints (CommAlgCat.of R R) :=
    (G.points.mapIso (ringTestSelfIso R).op).groupIsoToMulEquiv x
  let f : CommAlgCat.of (CommRingCat.of R) R ⟶ CommAlgCat.of (CommRingCat.of R) T :=
    CommAlgCat.ofHom (Algebra.ofId R T)
  have hx : baseChangeBasePointsEquiv (Spec.algebraMap R T) G
      (baseChangeSectionHom (Spec.algebraMap R T) G x) = G.affinePointMap f xR := by
    apply Over.OverMorphism.ext
    rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst, GroupScheme.affinePointMap_apply]
    change Spec.algebraMap R T ≫ x.left = Spec.algebraMap R T ≫ (𝟙 _ ≫ x.left)
    rw [Category.id_comp]
  change ((affinePointsEquiv hc H (CommAlgCat.of (CommRingCat.of R) T)
    (baseChangeBasePointsEquiv (Spec.algebraMap R T) G
      (baseChangeSectionHom (Spec.algebraMap R T) G x))).1 : Matrix n n (S ⊗[R] T)) = _
  rw [hx, affinePointsEquiv_naturality]
  change ((affinePointsEquiv hc H _ xR).1 : Matrix n n (S ⊗[R] R)).map
      (tensorMap (S := S) (CommAlgCat.ofHom (Algebra.ofId R T))) = _
  rw [tensorMap_ofId]
  rfl

/-- Sections agree over `R ⧸ I` precisely when all their integral matrix entries agree
modulo the extension of `I` to `S`. -/
theorem baseChangeSectionHom_quotient_eq_iff (I : Ideal R)
    (x y : rationalPoints (groupScheme hc H)) :
    baseChangeSectionHom (Spec.algebraMap R (R ⧸ I)) (groupScheme hc H) x =
      baseChangeSectionHom (Spec.algebraMap R (R ⧸ I)) (groupScheme hc H) y ↔
    ∀ i j, (integralMatrixEquiv hc H x).1.val i j - (integralMatrixEquiv hc H y).1.val i j ∈
      I.map (algebraMap R S) := by
  let e := baseChangeMatrixEquiv hc H (R ⧸ I)
  let q := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
  have hmatrix (a b : specialUnitarySubgroup (tensorForm hc H (CommAlgCat.of R (R ⧸ I)))) :
      a = b ↔ (a.1 : Matrix n n (S ⊗[R] (R ⧸ I))) = b.1 :=
    ⟨fun h => congrArg (fun z => z.1.val) h, fun h => Subtype.ext (Units.ext h)⟩
  rw [← e.injective.eq_iff, hmatrix]
  change ((baseChangeMatrixEquiv hc H (R ⧸ I) (baseChangeSectionHom _ _ x)).1 :
      Matrix n n (S ⊗[R] (R ⧸ I))) =
    (baseChangeMatrixEquiv hc H (R ⧸ I) (baseChangeSectionHom _ _ y)).1 ↔ _
  rw [baseChangeMatrixEquiv_sectionHom, baseChangeMatrixEquiv_sectionHom]
  refine (Iff.intro (fun h i j => congrArg (fun M => M i j) h) Matrix.ext).trans ?_
  apply forall_congr' fun i => forall_congr' fun j => ?_
  let a := (integralMatrixEquiv hc H x).1.val i j
  let b := (integralMatrixEquiv hc H y).1.val i j
  change q (Ideal.Quotient.mk _ a) = q (Ideal.Quotient.mk _ b) ↔ a - b ∈ I.map (algebraMap R S)
  rw [q.injective.eq_iff, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]

end RingModel

end Langlands.GroupScheme.HermitianMatrix
