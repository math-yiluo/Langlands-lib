import Langlands.Stabilization.Geometric.Descent.SL2Pair.Centralizer
import Langlands.Stabilization.Geometric.Descent.ConnectedCentralizer
import Langlands.Stabilization.Singular.SL2ProductProof
import Langlands.Stabilization.Singular.SL2ProductEllipticProof
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # The quarter-turn centralizer: proof -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot
open Langlands.Endoscopy.EllipticSL2

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

/-- `-1` is not a square in `ℚ`, so `ℚ[i]` is a quadratic field. -/
theorem not_isSquare_neg_one : ¬ IsSquare (-1 : ℚ) :=
  fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r]

theorem isUnit_imaginaryUnit_im (R : Type*) [CommRing R] :
    IsUnit (imaginaryUnit R).val.val.im := by
  rw [imaginaryUnit_im]
  exact isUnit_one

/-- Pairs commuting with the quarter turn in the first factor are exactly the
norm-one pairs, with unique coordinates. -/
theorem commute_rotation_iff (R : Type) [CommRing R] (g : SL(2, R) × SL(2, R)) :
    Commute g (rotation R, 1) ↔
      ∃! w : Torus (-1 : R) × SL(2, R), (embed (-1 : R) w.1, w.2) = g := by
  rw [← embed_imaginaryUnit]
  exact Singular.sl2Product.{0}.1 R (-1) (imaginaryUnit R) (isUnit_imaginaryUnit_im R) g

theorem group_isConnectedReductive : IsConnectedReductive (group ℚ) :=
  DirectProduct.isConnectedReductive_tensor (SpecialLinear.isConnectedReductive ℚ (Fin 2) 0)
    (SpecialLinear.isConnectedReductive ℚ (Fin 2) 0)

theorem model_isConnectedReductive : IsConnectedReductive (model ℚ) := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one⟩
  exact DirectProduct.isConnectedReductive_tensor
    (WeilGm.normOne_isTorus_of_finite_separable ℚ
      (Extension (-1 : ℚ))).isConnectedReductive_of_fieldSplitting
    (SpecialLinear.isConnectedReductive ℚ (Fin 2) 0)

theorem represents : ((group ℚ).pointCentralizer (c ℚ)).IsRepresentedBy (modelι ℚ) := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one⟩
  obtain ⟨-, -, h, -⟩ := Singular.sl2Product.{0}.2 ℚ (-1) (imaginaryUnit ℚ)
    (by rw [imaginaryUnit_im]; exact one_ne_zero)
  rw [c_eq_rationalSection]
  exact h

theorem central_eq_zero (m : (Gm (Spec (CommRingCat.of ℚ))).toGrp ⟶ model ℚ)
    (hm : IsCentral m) : m = 0 := by
  have : Fact (¬ IsSquare (-1 : ℚ)) := ⟨not_isSquare_neg_one⟩
  exact Singular.sl2ProductElliptic.{0} ℚ (-1) m hm

theorem centralizer : CentralizerStatement := by
  refine ⟨commute_rotation_iff, group_isConnectedReductive, model_isConnectedReductive,
    represents, central_eq_zero, ?_⟩
  intro h
  have hc := ConnectedCentralizer.reductive h (c ℚ) represents model_isConnectedReductive
  refine ⟨hc, ⟨(ConnectedCentralizer.neutralIso h (c ℚ) hc).trans
      (ConnectedCentralizer.fullIso h (c ℚ) represents), ?_⟩,
    ⟨ConnectedCentralizer.descendantIso h (c ℚ) represents hc,
      ConnectedCentralizer.descendantIso_hom_comp h (c ℚ) represents hc⟩,
    ConnectedCentralizer.component_card h (c ℚ) hc⟩
  rw [Iso.trans_hom, Category.assoc, ConnectedCentralizer.fullIso_hom_comp,
    ConnectedCentralizer.neutralIso_hom]
  rfl

end Langlands.Stabilization.Geometric.Descent.SL2Pair
