import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentEvaluation
import Langlands.AlgebraicGeometry.AffineCechDeRhamCoverPullback
import Langlands.AlgebraicGeometry.Picard.DualNumberScaling
import Langlands.AlgebraicGeometry.Picard.DualNumberDeformationPresentation

/-! # Tangent evaluation on actual sections of a dual-number thickening -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.GroupScheme.GeneralLinear.DualNumber (coefficientMap)

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  {g : Y ⟶ Spec (CommRingCat.of k)}

/-- The section equivalence of the actual thickening respects the original field
structure when the thickening is viewed over the field through its projection. -/
def sectionDualNumberAlgEquiv (V : X.Opens) :
    DualNumber ((sectionAlgebras f).obj (op V)) ≃ₐ[k]
      (sectionAlgebras (projection f ≫ f)).obj (op (projection f ⁻¹ᵁ V)) where
  toRingEquiv := sectionEquiv f V
  commutes' c := by
    change sectionEquiv f V (TrivSqZeroExt.inl (baseSectionMap f V c)) =
      baseSectionMap (projection f ≫ f) (projection f ⁻¹ᵁ V) c
    rw [sectionEquiv_apply, sectionMap_inl]
    exact congrArg (fun h => h.hom c) (baseSectionMap_comp_app f (projection f) V)

variable (a : thickening f ⟶ Y) (ha : a ≫ g = projection f ≫ f)

/-- The actual pullback on a compatible pair of opens, written in dual-number
coordinates over the sections of the original scheme. -/
def tangentSectionMap {V : X.Opens} {W : Y.Opens} (h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W) :
    (sectionAlgebras g).obj (op W) →ₐ[k] DualNumber ((sectionAlgebras f).obj (op V)) :=
  (sectionDualNumberAlgEquiv (f := f) V).symm.toAlgHom.comp (sectionAlgHomOver a ha h)

lemma sectionEquiv_tangentSectionMap {V : X.Opens} {W : Y.Opens}
    (h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W) (x : Γ(Y, W)) :
    sectionEquiv f V (tangentSectionMap a ha h x) = a.appLE W (projection f ⁻¹ᵁ V) h x :=
  (sectionDualNumberAlgEquiv (f := f) V).apply_symm_apply _

/-- Restrictions of actual pulled-back sections are computed coefficientwise
in their dual-number coordinates. -/
lemma tangentSectionMap_natural {V V' : X.Opens} {W W' : Y.Opens}
    (eV : V' ≤ V) (eW : W' ≤ W) (h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W)
    (h' : projection f ⁻¹ᵁ V' ≤ a ⁻¹ᵁ W') (x : Γ(Y, W)) :
    coefficientMap (X.presheaf.map (homOfLE eV).op).hom (tangentSectionMap a ha h x) =
      tangentSectionMap a ha h' (Y.presheaf.map (homOfLE eW).op x) := by
  apply (sectionEquiv f V').injective
  rw [← sectionEquiv_naturality f eV, sectionEquiv_tangentSectionMap, sectionEquiv_tangentSectionMap]
  change (a.appLE W (projection f ⁻¹ᵁ V) h ≫
      (thickening f).presheaf.map (homOfLE ((projection f).preimage_mono eV)).op) x =
    (Y.presheaf.map (homOfLE eW).op ≫ a.appLE W' (projection f ⁻¹ᵁ V') h') x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

variable {V : X.Opens} {W : Y.Opens} (h : projection f ⁻¹ᵁ V ≤ a ⁻¹ᵁ W)

/-- Evaluate a relative one-form on the direction of the actual thickening map. -/
abbrev tangentSectionEvaluation :
    (oneForms g).obj (op W) →ₗ[k] (functions f).obj (op V) := by
  change Ω[((sectionAlgebras g).obj (op W))⁄k] →ₗ[k] (sectionAlgebras f).obj (op V)
  exact RelativeForms.epsilonEvaluation (tangentSectionMap a ha h)

/-- Evaluation of a logarithmic differential gives the coefficient of the
actual pulled-back unit after dividing by the lift of its constant term. -/
lemma tangentSectionEvaluation_dlog (v : Γ(Y, W)ˣ) :
    tangentSectionEvaluation a ha h (dlogSection g v) =
      (unitCoefficient f V (Units.map (a.appLE W (projection f ⁻¹ᵁ V) h).hom.toMonoidHom v)).toAdd := by
  let w := Units.map (a.appLE W (projection f ⁻¹ᵁ V) h).hom.toMonoidHom v
  let c := (unitCoefficient f V w).toAdd
  let r := unitReduction f V w
  have hw : coefficientUnit f V c * liftUnit f V r = w := by
    have e := congrArg Subtype.val ((unitKernelEquiv f V).apply_symm_apply (normalizeUnit f V w))
    change coefficientUnit f V c = w * (liftUnit f V r)⁻¹ at e
    rw [e, mul_assoc, inv_mul_cancel, mul_one]
  let z : DualNumber ((sectionAlgebras f).obj (op V)) := ⟨1, c⟩
  let z' : DualNumber ((sectionAlgebras f).obj (op V)) := TrivSqZeroExt.inl (r : Γ(X, V))
  have hz : sectionEquiv f V z = (coefficientUnit f V c : Γ(thickening f, projection f ⁻¹ᵁ V)) := by
    rw [coefficientUnit_val, sectionEquiv_apply, sectionMap_apply]
    change (projection f).app V 1 + (projection f).app V c * epsilonSection f V =
      1 + (projection f).app V c * epsilonSection f V
    rw [map_one]
  have hr : sectionEquiv f V z' =
      (liftUnit f V r : Γ(thickening f, projection f ⁻¹ᵁ V)) := by
    change sectionEquiv f V (TrivSqZeroExt.inl (r : Γ(X, V))) = _
    rw [sectionEquiv_apply, sectionMap_inl]
    rfl
  have hg : tangentSectionMap a ha h (v : Γ(Y, W)) = z * z' := by
    apply (sectionEquiv f V).injective
    rw [sectionEquiv_tangentSectionMap]
    change (w : Γ(thickening f, projection f ⁻¹ᵁ V)) =
      sectionEquiv f V (z * z')
    rw [map_mul, hz, hr, ← Units.val_mul, hw]
  have hs : (tangentSectionMap a ha h (v : Γ(Y, W))).snd = c * (r : Γ(X, V)) := by
    have e := congrArg (fun x : DualNumber ((sectionAlgebras f).obj (op V)) => x.snd) hg
    refine e.trans ?_
    change (1 : Γ(X, V)) * 0 + c * (r : Γ(X, V)) = _
    rw [mul_zero, zero_add]
  have hi : (tangentSectionMap a ha h ((v⁻¹ : _) : Γ(Y, W))).fst = ((r⁻¹ : _) : Γ(X, V)) := by
    rw [← reductionMap_sectionEquiv f V, sectionEquiv_tangentSectionMap]
    exact congrArg (fun x : Γ(X, V)ˣ => (x : Γ(X, V)))
      (map_inv (unitReduction f V) w)
  change RelativeForms.epsilonEvaluation (tangentSectionMap a ha h)
      (RelativeForms.dlog (sectionUnit g v)) = c
  rw [RelativeForms.epsilonEvaluation_dlog_coefficients]
  change (tangentSectionMap a ha h ((v⁻¹ : _) : Γ(Y, W))).fst *
    (tangentSectionMap a ha h (v : Γ(Y, W))).snd = c
  rw [hi, hs, mul_left_comm, Units.inv_mul, mul_one]

end Langlands.AlgebraicGeometry.AffineCechDeRham
