import Langlands.GroupScheme.AffinePointTopology
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.SpecialLinear
import Mathlib.Topology.Algebra.Group.Matrix

/-! # Actual special linear points and the matrix topology -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MvPolynomial Topology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SpecialLinear

set_option backward.isDefEq.respectTransparency false

variable (n : Type) [Fintype n] [DecidableEq n] (R : CommRingCat.{u})
  (S : CommAlgCat.{u} R)

/-- Actual regular-function evaluation gives the corresponding matrix entry. -/
theorem affinePointsEquiv_entry_evaluation
    (x : (groupScheme n R).affinePoints S) (i j : n) :
    affinePointsEquiv n R S x i j =
      (groupScheme n R).affinePointEvaluation S x (entrySection n R i j) := by
  have h := congrArg (fun g : Matrix.SpecialLinearGroup n Γ(Spec (CommRingCat.of S), ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom (g i j))
    (Corepresented.pointsEquiv_eq_affinePointsEquiv (functor n R) (corepresentableBy n R) S x)
  change (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom (pointsEquiv n R _ x i j) =
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom
      ((Corepresented.affineSectionsIso S).inv.hom.toRingHom
        (affinePointsEquiv n R S x i j)) at h
  rw [pointsEquiv_apply_apply, Corepresented.affineSectionsIso_inv_ringHom] at h
  exact (h.trans (congrArg (fun f : CommRingCat.of S ⟶ CommRingCat.of S =>
    f.hom (affinePointsEquiv n R S x i j))
    (Scheme.ΓSpecIso (CommRingCat.of S)).inv_hom_id)).symm

variable [TopologicalSpace S]

/-- The affine point comparison is continuous for the matrix topology. -/
theorem continuous_affinePointsEquiv : Continuous (affinePointsEquiv n R S) := by
  show Continuous (fun x => (affinePointsEquiv n R S x : Matrix.SpecialLinearGroup n S))
  refine continuous_induced_rng.mpr ?_
  show Continuous (fun x =>
    ((affinePointsEquiv n R S x : Matrix.SpecialLinearGroup n S) : Matrix n n S))
  apply continuous_matrix
  intro i j
  change Continuous (fun x : (groupScheme n R).affinePoints S =>
    affinePointsEquiv n R S x i j)
  simp_rw [affinePointsEquiv_entry_evaluation]
  exact (groupScheme n R).continuous_affinePointEvaluation S _

variable [IsTopologicalRing S]

/-- Every fixed coordinate-algebra element is a continuous function of a
determinant-one matrix. -/
theorem continuous_classify (a : CoordinateRing n R) :
    Continuous (fun g : Matrix.SpecialLinearGroup n S => classify (R := R) g a) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Continuous (fun g : Matrix.SpecialLinearGroup n S => classify g (quotient n R p))
  simp_rw [classify_quotient]
  induction p using MvPolynomial.induction_on with
  | C r =>
      simpa only [aeval_C] using
        (continuous_const : Continuous (fun _ : Matrix.SpecialLinearGroup n S => algebraMap R S r))
  | add p q hp hq =>
      simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
      rw [show (fun g : Matrix.SpecialLinearGroup n S => aeval (values g) (p * X i)) =
        (fun g => aeval (values g) p * values g i) by funext g; rw [map_mul, aeval_X]]
      apply hp.fun_mul
      obtain ⟨i, j⟩ := i
      exact (continuous_apply j).comp
        (Matrix.SpecialLinearGroup.continuous_apply _ continuous_id i)

omit [TopologicalSpace S] [IsTopologicalRing S] in
/-- Evaluating a spectrum point applies its algebra map to the global coordinate. -/
theorem affinePointEvaluation_map_classify (g : Matrix.SpecialLinearGroup n S)
    (a : Γ((groupScheme n R).X.left, ⊤)) :
    (groupScheme n R).affinePointEvaluation S
      ((algSpec R).map (CommAlgCat.ofHom (classify (R := R) g)).op) a =
        classify g ((Scheme.ΓSpecIso (CommRingCat.of (CoordinateRing n R))).hom a) := by
  change (((Spec.map (CommRingCat.ofHom (classify (R := R) g).toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom) a) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-- The inverse point comparison is continuous by polynomial evaluation in entries. -/
theorem continuous_affinePointsEquiv_symm :
    Continuous (affinePointsEquiv n R S).symm := by
  apply ((groupScheme n R).continuous_affinePoints_iff S _).mpr
  intro a
  change Continuous (fun g : Matrix.SpecialLinearGroup n S =>
    (groupScheme n R).affinePointEvaluation S ((affinePointsEquiv n R S).symm g) a)
  simp_rw [affinePointsEquiv_symm_apply, affinePointEvaluation_map_classify]
  exact continuous_classify n R S _

/-- The actual affine points of `SL` are the determinant-one matrices, with their
subspace topology. -/
def affinePointsHomeomorph :
    (groupScheme n R).affinePoints S ≃ₜ* Matrix.SpecialLinearGroup n S where
  toMulEquiv := affinePointsEquiv n R S
  continuous_toFun := continuous_affinePointsEquiv n R S
  continuous_invFun := continuous_affinePointsEquiv_symm n R S

@[simp] theorem affinePointsHomeomorph_apply (x : (groupScheme n R).affinePoints S) :
    affinePointsHomeomorph n R S x = affinePointsEquiv n R S x := rfl

@[simp] theorem affinePointsHomeomorph_symm_apply (g : Matrix.SpecialLinearGroup n S) :
    (affinePointsHomeomorph n R S).symm g = (affinePointsEquiv n R S).symm g := rfl

end Langlands.GroupScheme.SpecialLinear
