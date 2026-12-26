import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.GaloisPointDescent
import Langlands.GroupScheme.Torus.FrobeniusConjugate

/-! # Galois descent of homomorphisms from their points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

universe u

namespace DiagramExistence

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "A" => CommAlgCat.of F K

variable {X Y : GroupScheme (Spec (CommRingCat.of F))}

private theorem points_comm (f : baseChanged F K X ⟶ baseChanged F K Y)
    (hf : ∀ (σ : K ≃ₐ[F] K) (x : X.affinePoints A),
      baseChangeCoeffEquiv F K Y (rationalPoints.map f ((baseChangeCoeffEquiv F K X).symm (σ • x))) =
        σ • baseChangeCoeffEquiv F K Y (rationalPoints.map f ((baseChangeCoeffEquiv F K X).symm x)))
    (σ : K ≃ₐ[F] K) (t : rationalPoints (baseChanged F K X)) :
    rationalPoints.map f (rationalConjugate F K X σ t) =
      rationalConjugate F K Y σ (rationalPoints.map f t) := by
  apply (baseChangeCoeffEquiv F K Y).injective
  have h1 := hf σ (baseChangeCoeffEquiv F K X t)
  rw [MulEquiv.symm_apply_apply] at h1
  have ht : rationalConjugate F K X σ t =
      (baseChangeCoeffEquiv F K X).symm (σ • baseChangeCoeffEquiv F K X t) := by
    rw [MulEquiv.eq_symm_apply, baseChangeCoeffEquiv_rationalConjugate]
    rfl
  rw [ht, h1, baseChangeCoeffEquiv_rationalConjugate]
  rfl

private theorem basePoint_comp_map {S S' : Scheme.{u}} (a : S' ⟶ S) {P Q : GroupScheme S}
    {Z : GroupScheme S'} (f : P ⟶ Q) (j : (GroupScheme.baseChange a).obj Q ⟶ Z)
    (y : Over.mk (𝟙 S) ⟶ P.X) :
    baseChangeBasePoint a P y ≫ ((GroupScheme.baseChange a).map f ≫ j).hom.hom =
      baseChangeBasePoint a Q (y ≫ f.hom.hom) ≫ j.hom.hom := by
  rw [← baseChangeSectionHom_eq_baseChangeBasePoint,
    ← baseChangeSectionHom_eq_baseChangeBasePoint, baseChangeSectionHom_comp_map]

/-- Compatibility with the canonical descent isomorphisms, from the transport of
points.  Every object is a variable, so the lemma is instantiated by its
arguments. -/
private theorem compat_of_descentBasePoint {L : Type u} [Field L] [IsAlgClosed L]
    {B : Scheme.{u}} (b : Spec (CommRingCat.of L) ⟶ B)
    (a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of L)) (ha : a ≫ b = b)
    (G H : GroupScheme B)
    [IsReduced ((GroupScheme.baseChange b).obj G).X.left]
    [LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom]
    [IsSeparated ((GroupScheme.baseChange b).obj H).X.hom]
    (f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H)
    (hsurj : ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ ((GroupScheme.baseChange b).obj G).X,
      ∃ x, descentBasePoint b a ha G x = y)
    (hf : ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ ((GroupScheme.baseChange b).obj G).X,
      descentBasePoint b a ha H (x ≫ f.hom.hom) = descentBasePoint b a ha G x ≫ f.hom.hom) :
    (GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha H).hom =
      (descentBaseChangeIso b a ha G).hom ≫ f := by
  rw [← Iso.inv_comp_eq]
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← hf x]
  unfold descentBasePoint
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc, basePoint_comp_map]

private theorem compat_of_points [IsAlgClosed K] [IsAffineHom X.X.hom] [Smooth X.X.hom]
    [IsAffineHom Y.X.hom]
    (f : baseChanged F K X ⟶ baseChanged F K Y) (σ : K ≃ₐ[F] K)
    (hrc : ∀ (t : rationalPoints (baseChanged F K X)),
      rationalPoints.map f (rationalConjugate F K X σ t) =
        rationalConjugate F K Y σ (rationalPoints.map f t)) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map f ≫
        (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) Y).hom =
      (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) X).hom ≫ f := by
  let b := baseMap F K
  have : Smooth (baseChanged F K X).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd X.X.hom b))
  have : IsAffineHom (baseChanged F K Y).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd Y.X.hom b))
  have : IsReduced (baseChanged F K X).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (baseChanged F K X).X.hom
  refine compat_of_descentBasePoint (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) X Y f (fun y => ?_) (fun x => ?_)
  · obtain ⟨x, rfl⟩ := (rationalConjugate F K X σ).surjective y
    exact ⟨x, (rationalConjugate_eq_of_fst F K X σ x
      (descentBasePoint (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) X x)
      (descentBasePoint_fst _ _ _ _ x)).symm⟩
  · show descentBasePoint (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) Y
        (rationalPoints.map f x) = rationalPoints.map f
          (descentBasePoint (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) X x)
    rw [← rationalConjugate_eq_of_fst F K Y σ (rationalPoints.map f x)
        (descentBasePoint (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) Y
          (rationalPoints.map f x)) (descentBasePoint_fst _ _ _ _ _),
      ← rationalConjugate_eq_of_fst F K X σ x
        (descentBasePoint (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) X x)
        (descentBasePoint_fst _ _ _ _ x)]
    exact (hrc x).symm

/-- A homomorphism over the separable closure whose action on points commutes
with the Galois action descends to the ground field. -/
theorem descend_of_points [IsGalois F K] [IsAlgClosed K] [IsAffineHom X.X.hom] [Smooth X.X.hom] [IsAffineHom Y.X.hom]
    (f : baseChanged F K X ⟶ baseChanged F K Y)
    (hf : ∀ (σ : K ≃ₐ[F] K) (x : X.affinePoints A),
      baseChangeCoeffEquiv F K Y (rationalPoints.map f ((baseChangeCoeffEquiv F K X).symm (σ • x))) =
        σ • baseChangeCoeffEquiv F K Y (rationalPoints.map f ((baseChangeCoeffEquiv F K X).symm x))) :
    ∃ f₀ : X ⟶ Y, (GroupScheme.baseChange (algebraBaseMap F K)).map f₀ = f :=
  Descent.GaloisHom.exists_hom f (fun σ => compat_of_points f σ (points_comm f hf σ))

end DiagramExistence

end Langlands.Endoscopy.Weighted
