import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.GroupScheme.Rational.SteinbergGaloisDerivatives
import Langlands.GroupScheme.CorepresentedSmooth

/-! # Recovering scalar descent of an additive line from its geometric points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.AlternatingChart

open GroupScheme GroupScheme.GaloisPointComparison TwistedElliptic.PinnedTwist
open private natural_section from Langlands.Stabilization.TwistedElliptic.InnerFormPinning

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of K) 1
local notation "HK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (baseMap k K)) H

local instance affineLine : IsAffineHom (Ga).X.hom := VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1
local instance affineHK : IsAffineHom (HK).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom (baseMap k K))
  infer_instance

private theorem cancel {A B D : GroupScheme (Spec (CommRingCat.of K))}
    (e : A ≅ B) (g : A ⟶ D) (x : rationalPoints A) :
    rationalPoints.map (e.symm.hom ≫ g) (rationalPoints.map e.hom x) =
      rationalPoints.map g x := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Category.assoc, ← Grp.comp_hom_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

variable [IsAlgClosed K]

private theorem line_ext {A : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom A.X.hom]
    {g g' : Ga ⟶ A} (h : ∀ x, rationalPoints.map g x = rationalPoints.map g' x) : g = g' := by
  have : Smooth (Ga).X.hom := Corepresented.smooth_groupScheme_iff.mpr inferInstance
  have : IsReduced (Ga).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ (Ga).X.hom
  apply Grp.hom_ext
  exact hom_ext_rationalPoints h

private theorem compare_lines {B D : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom D.X.hom] (u : B ⟶ D) (g g' : Ga ⟶ D) (e : B ≅ Ga)
    (s : MulAut (rationalPoints D)) (b : rationalPoints Ga → rationalPoints B)
    (hs : Function.Surjective (fun x => rationalPoints.map e.hom (b x)))
    (h : ∀ x, s (rationalPoints.map g x) = rationalPoints.map g' (rationalPoints.map e.hom (b x)))
    (hn : ∀ x, s (rationalPoints.map g x) = rationalPoints.map u (b x)) :
    g' = e.symm.hom ≫ u := by
  apply line_ext
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact (h x).symm.trans ((hn x).trans (cancel e u (b x)).symm)

private theorem semilinear_curve (σ : K ≃ₐ[k] K) (g g' : Ga ⟶ HK)
    (hs : Function.Surjective (fun x => rationalPoints.map
      (VectorGroup.baseEndomorphismIso (galoisBaseMap k K σ) 1).hom
      (baseChangeSectionHom (galoisBaseMap k K σ) Ga x)))
    (h : ∀ x, rationalConjugate k K H σ (rationalPoints.map g x) =
      rationalPoints.map g' (rationalPoints.map (VectorGroup.baseEndomorphismIso
        (galoisBaseMap k K σ) 1).hom (baseChangeSectionHom (galoisBaseMap k K σ) Ga x))) :
    g' = semilinearDescentHom (baseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) H (VectorGroup.baseEndomorphismIso (galoisBaseMap k K σ) 1).symm g := by
  exact compare_lines
    ((GroupScheme.baseChange (galoisBaseMap k K σ)).map g ≫
      (descentBaseChangeIso (baseMap k K) (galoisBaseMap k K σ)
        (galoisBaseMap_over k K σ) H).hom) g g'
    (VectorGroup.baseEndomorphismIso (galoisBaseMap k K σ) 1)
    (rationalConjugate k K H σ) (baseChangeSectionHom (galoisBaseMap k K σ) Ga) hs h
    (natural_section (H := H) σ g)

local notation "HA" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) H

local instance affineHA : IsAffineHom (HA).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

omit [IsAlgClosed K] in
private theorem derivative (σ : K ≃ₐ[k] K) (g g' : Ga ⟶ HA)
    (ht : g' = semilinearDescentHom (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) H (VectorGroup.baseEndomorphismIso (galoisBaseMap k K σ) 1).symm g) :
    Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear g K (VectorGroup.standardEpsilon K)) =
      Lie.targetMapLinear g' K (VectorGroup.standardEpsilon K) := by
  subst g'
  exact (VectorGroup.derivative_of_scalar_descent k K H g σ _
    (VectorGroup.semilinearDescentHom_scalarPoint (algebraBaseMap k K) (galoisBaseMap k K σ)
      (galoisBaseMap_over k K σ) H g)).symm

/-- Equality on geometric points with conjugated parameters suffices to identify
    the semilinear image of the tangent vector. -/
theorem differential_of_point_transport (σ : K ≃ₐ[k] K) (g g' : Ga ⟶ HA)
    (hs : Function.Surjective (fun x => rationalPoints.map
      (VectorGroup.baseEndomorphismIso (galoisBaseMap k K σ) 1).hom
      (baseChangeSectionHom (galoisBaseMap k K σ) Ga x)))
    (h : ∀ x, rationalConjugate k K H σ (rationalPoints.map g x) =
      rationalPoints.map g' (rationalPoints.map (VectorGroup.baseEndomorphismIso
        (galoisBaseMap k K σ) 1).hom (baseChangeSectionHom (galoisBaseMap k K σ) Ga x))) :
    Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear g K (VectorGroup.standardEpsilon K)) =
      Lie.targetMapLinear g' K (VectorGroup.standardEpsilon K) := by
  exact derivative σ g g' (semilinear_curve σ g g' hs h)

end Langlands.Stabilization.Descent.AlternatingChart
