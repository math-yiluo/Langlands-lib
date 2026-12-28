import Langlands.Endoscopy.Rigid.Global.DualDiagonal
import Langlands.Endoscopy.Rigid.Global.PointedImageStatement

/-! # Pairing a family of local rigid classes with a diagonal element

Kaletha, *Global rigid inner forms*, §§3.8 and 4.1. The local pairing on
pointed classes factors through the local simply connected quotient.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois GroupScheme.AlgebraicFundamentalGroup Multiplicative

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] (ιF : PlaceEmbeddings F (AlgebraicClosure F))
  {W : LocalExtensions F} (hW : W.IsCanonical) {X : ReductiveObject F}
  (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q) (v : Place F)

local notation "hv" => completedReductivePair_valid X v h

/-- The local rigid pairing with the canonical normalization at the completion. -/
def placePairing (x : LocalRigidClasses W X v) (s : ReductiveDualPlus hv) : ℂˣ :=
  reductivePairing (localReductiveFamily hW v) (completedReductivePair X v) hv
    (localProjection W X v x) s

theorem placePairing_trivial (s : ReductiveDualPlus hv) :
    placePairing hW h v (localTrivial W X v) s = 1 := by
  change s (ofAdd ((localReductiveEquiv hW v h).symm (localBasepoint W X v)).val) = 1
  rw [← localReductiveEquiv_zero hW v h, Equiv.symm_apply_apply, Submodule.coe_zero,
    ofAdd_zero, map_one]

theorem placePairing_mul (x : LocalRigidClasses W X v) (s t : ReductiveDualPlus hv) :
    placePairing hW h v x (s * t) = placePairing hW h v x s * placePairing hW h v x t := rfl

theorem placePairing_inv (x : LocalRigidClasses W X v) (s : ReductiveDualPlus hv) :
    placePairing hW h v x s⁻¹ = (placePairing hW h v x s)⁻¹ := rfl

theorem placePairing_sameComponent (x : LocalRigidClasses W X v) {s t : ReductiveDualPlus hv}
    (hst : SameComponent s t) : placePairing hW h v x s = placePairing hW h v x t := by
  rw [← mul_inv_eq_one, ← placePairing_inv, ← placePairing_mul]
  exact hst _ (YbarTorsion.le_torsion hv
    ((localReductiveEquiv hW v h).symm (localProjection W X v x)).property)

/-- Every family in the pointed sum gives a product with finite support, even
when the dual elements vary arbitrarily from place to place. -/
theorem placePairing_finite (x : RestrictedRigidH1 W X)
    (s : ∀ w, ReductiveDualPlus (completedReductivePair_valid X w h)) :
    {w | placePairing hW h w (x.val w) (s w) ≠ 1}.Finite := by
  refine x.property.subset fun w hw he => hw ?_
  rw [he, placePairing_trivial]

/-- Product against a diagonal element on the original pointed classes. -/
theorem placePairing_product (x : RestrictedRigidH1 W X) (s : ReductiveDualPlus h) :
    (∏ᶠ w, placePairing hW h w (x.val w) (diagonalPlus ιF h a w s)) =
      s (ofAdd (pointedObstruction ιF hW h a x).val) :=
  diagonalPlus_product ιF h a s ((reductiveSumEquiv hW h).symm x.project)

/-- A vanishing obstruction is equivalent to orthogonality to the whole diagonal. -/
theorem pointedObstruction_zero_iff_products (x : RestrictedRigidH1 W X) :
    pointedObstruction ιF hW h a x = 0 ↔ ∀ s : ReductiveDualPlus h,
      (∏ᶠ w, placePairing hW h w (x.val w) (diagonalPlus ιF h a w s)) = 1 := by
  constructor
  · intro hx s
    rw [placePairing_product, hx, Submodule.coe_zero, ofAdd_zero, map_one]
  · intro hx
    apply Subtype.ext
    apply PairingKernel.eq_zero_of_forall_character
    intro s
    exact (placePairing_product ιF hW h a x s).symm.trans (hx s)

variable {ιF} {E : PExtension ιF} {I : ReductiveFamily E}
  (L : ∀ w, LocalizingMap w E (W w))

/-- Reciprocity for the localizations of one global class. -/
theorem ReductiveFamily.Localizes.pairing_product (hi : I.Localizes)
    (x : SchemeRigidH1 X.z E) (s : ReductiveDualPlus h) :
    (∏ᶠ w, placePairing hW h w (schemeLocalization X.z (L w) x)
      (diagonalPlus ιF h a w s)) = 1 :=
  (pointedObstruction_zero_iff_products ιF hW h a (hi.pointedTotal hW h L x)).mp
    (hi.pointedObstruction_zero hW h a L x) s

/-- Dual form of the pointed image criterion, including the real places. -/
theorem pairing_products_iff_global (him : PointedImageStatement.{u})
    {B : Tower F} (hB : B.Admissible ιF) (hE : E.toClass.IsCanonical B)
    (x : RestrictedRigidH1 W X) :
    (∀ s : ReductiveDualPlus h,
      (∏ᶠ w, placePairing hW h w (x.val w) (diagonalPlus ιF h a w s)) = 1) ↔
    ∃ y : SchemeRigidH1 X.z E, ∀ w, schemeLocalization X.z (L w) y = x.val w :=
  (pointedObstruction_zero_iff_products ιF hW h a x).symm.trans
    ((him F ιF B hB E.toClass hE E E.represents_toClass W hW L X h).2 a x)

end Langlands.Endoscopy.Rigid.Global
