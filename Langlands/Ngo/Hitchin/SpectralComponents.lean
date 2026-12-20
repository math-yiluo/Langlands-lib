import Langlands.Ngo.Hitchin.UnitComponents
import Langlands.Ngo.Hitchin.LinearSpectralStrata
import Langlands.AlgebraicGeometry.NormalizationModuli.CurveFlat

/-! # Components of the spectral unit group on geometric fibres -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj ENat

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Comparison
variable {K : Type u} [Field K] {Y Z : Over (Spec (.of K))} (p : Z ⟶ Y)
  {J : CommGroupScheme Y.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
  [IsFinite p.left] [Flat p.left] [LocallyOfFinitePresentation p.left]
  {E : UnitRestriction p.left J} (F : UnitTorsorEquivalence E)
  (L : GmFrameEquivalence.{u}) (t : UnitTorsorStatement.{u})

attribute [local instance] isAffineHom_gm smooth_gm

/-- On components the inverse of restriction sends the class of a torsor
to that of the corresponding multiplicative torsor on the cover. -/
def UnitTorsorEquivalence.gmComponents : picardComponents Y J ≃+ picardComponents Z (Gm Z.left) :=
  (F.componentsEquiv p L (E.familyEquivalence p t)).trans (L.componentsEquiv Z).symm

theorem UnitTorsorEquivalence.gmComponents_class (P : FppfTorsor J.toGrp) :
    F.gmComponents p L t (picardClass Y J P) = picardClass Z (Gm Z.left) (F.equiv.inverse.obj P) := by
  apply (L.componentsEquiv Z).injective
  rw [gmComponents, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    F.componentsEquiv_class, L.componentsEquiv_class]
  rfl

include t in
/-- Transfer the normalization formula, retaining the normalization, line lifting
and framed kernel witnesses used for the degree coordinates. -/
theorem UnitTorsorEquivalence.multidegree {d : ℕ} (h : SpectralPicardFormula L Z d) :
    ∃ (W : Scheme.{u}) (_ : IsLocallyNoetherian W) (ξ : W ⟶ Z.left),
      IsCurveNormalization ξ ∧
      (∀ M : LineBundle W, ∃ N : LineBundle Z.left, Nonempty ((LineBundle.pullback ξ).obj N ≅ M)) ∧
      (∃ R : NormalizationKernel.Representation Z.hom ξ,
        topologicalKrullDim R.group.X.left = (d : WithBot ℕ∞)) ∧
      ∃ e : picardComponents Y J ≃+ (_root_.ConnectedComponents W → ℤ),
        ∀ P : FppfTorsor J.toGrp, e (picardClass Y J P) =
          normalizationMultidegree Z ξ ((F.lines L).inverse.obj P).of := by
  obtain ⟨W, hw, ξ, hξ, hl, hdim, e, he⟩ := h
  refine ⟨W, hw, ξ, hξ, hl, hdim, (F.gmComponents p L t).trans e, fun P => ?_⟩
  rw [AddEquiv.trans_apply, F.gmComponents_class]
  exact he _

end Comparison

namespace Spectral
variable {B : Scheme.{u}} (X : Over B) {n : ℕ} {D : LineBundle X.left}
  {S : Over B} (a : Parameter X (coefficientBundle D (n + 1)) S)
  {J : CommGroupScheme (coefficientBundle D (n + 1)).left}
  (E : UnitRestriction (incidenceMap D n).left J)
  {K : Type u} [Field K] (s : Spec (.of K) ⟶ S.left)

/-- The projection on the actual fibre of the spectral family. -/
def fiberMap : Over.mk (pullback.snd (curve X a).hom s) ⟶
    Over.mk (pullback.snd (projection X S) s) :=
  Over.homMk (normalizationBaseChange (projection X S) (π X a) s) (by
    simp [normalizationBaseChange, curve, π])

theorem fiberSquare : IsPullback (pullback.fst (curve X a).hom s) (fiberMap X a s).left
    (π X a) (pullback.fst (projection X S) s) :=
  NormalizationModuli.baseChange_square (projection X S) (π X a) s

instance fiberMap_finite : IsFinite (fiberMap X a s).left :=
  MorphismProperty.of_isPullback (fiberSquare X a s) (π_finite X a)

instance fiberMap_flat : Flat (fiberMap X a s).left :=
  MorphismProperty.of_isPullback (fiberSquare X a s) (π_flat X a)

instance fiberMap_lfp : LocallyOfFinitePresentation (fiberMap X a s).left :=
  MorphismProperty.of_isPullback (fiberSquare X a s) (π_lfp X a)

theorem fiberMap_finrank (x : (Over.mk (pullback.snd (projection X S) s)).left) :
    (fiberMap X a s).left.finrank x = n + 1 :=
  (Scheme.Hom.finrank_of_isPullback _ _ _ _ (fiberSquare X a s) x).trans (π_finrank X a _)

/-- Pull the same universal group back first along the characteristic
parameter, then to the fibre. -/
abbrev fiberGroup (J : CommGroupScheme (coefficientBundle D (n + 1)).left) :=
  (CommGroupScheme.baseChange (pullback.fst (projection X S) s)).obj (centralizer X J a)

def fiberUnits : UnitRestriction (fiberMap X a s).left (fiberGroup X a s J) :=
  (units X a E).baseChange (fiberSquare X a s)

variable [IsAffineHom J.X.hom] [Smooth J.X.hom]
  (t : UnitTorsorStatement.{u}) (L : GmFrameEquivalence.{u})

instance fiberGroup_affine : IsAffineHom (fiberGroup X a s J).X.hom := by
  have h : IsAffineHom (centralizer X J a).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom J.X.hom›
  exact MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ h

instance fiberGroup_smooth : Smooth (fiberGroup X a s J).X.hom :=
  MorphismProperty.pullback_snd (P := @Smooth) _ _ (centralizer_smooth X J a)

/-- Restriction of multiplicative torsors from the geometric fibre. -/
def fiberTorsors : UnitTorsorEquivalence (fiberUnits X a E s) :=
  (t _ _ (fiberUnits X a E s)).some

/-- Components of the symmetry groupoid for the group of units on a fibre. -/
def fiberComponents :
    picardComponents (Over.mk (pullback.snd (projection X S) s)) (fiberGroup X a s J) ≃+
      lineComponents (Over.mk (pullback.snd (curve X a).hom s)) :=
  (fiberUnits X a E s).components (fiberMap X a s) t L

theorem fiberComponents_class (P : FppfTorsor (fiberGroup X a s J).toGrp) :
    fiberComponents X a E s t L (picardClass _ _ P) =
      lineClass (Over.mk (pullback.snd (curve X a).hom s)) ((fiberTorsors X a E s t).toClass L P) := rfl

/-- On torsors restricted from the family, the component is computed by the
restriction of the associated class on the total spectral curve. -/
theorem fiberComponents_pull (F : UnitTorsorEquivalence (units X a E)) (P : Picard X J a) :
    fiberComponents X a E s t L (picardClass _ _ (P.pullback (pullback.fst (projection X S) s))) =
      lineClass (Over.mk (pullback.snd (curve X a).hom s))
        (Group.pullback (pullback.fst (curve X a).hom s) (F.toClass L P)) :=
  congrArg (lineClass _) (F.toClass_baseChange (fiberSquare X a s) (fiberTorsors X a E s t) L P)

/-- Apply the normalization formula on this fibre of the spectral family.
The degree of the recovered line on each normalized component computes the
corresponding coordinate of the component of the torsor. -/
theorem fiberMultidegree {d : ℕ}
    (h : SpectralPicardFormula L (Over.mk (pullback.snd (curve X a).hom s)) d) :
    let Z := Over.mk (pullback.snd (curve X a).hom s)
    let Y := Over.mk (pullback.snd (projection X S) s)
    ∃ (W : Scheme.{u}) (_ : IsLocallyNoetherian W) (ξ : W ⟶ Z.left),
      IsCurveNormalization ξ ∧
      (∀ M : LineBundle W, ∃ N : LineBundle Z.left, Nonempty ((LineBundle.pullback ξ).obj N ≅ M)) ∧
      (∃ R : NormalizationKernel.Representation Z.hom ξ,
        topologicalKrullDim R.group.X.left = (d : WithBot ℕ∞)) ∧
      ∃ e : picardComponents Y (fiberGroup X a s J) ≃+ (_root_.ConnectedComponents W → ℤ),
        ∀ P : FppfTorsor (fiberGroup X a s J).toGrp, e (picardClass Y _ P) =
          normalizationMultidegree Z ξ (((fiberTorsors X a E s t).lines L).inverse.obj P).of :=
  (fiberTorsors X a E s t).multidegree (fiberMap X a s) L t h

section Point
variable {b : Spec (.of K) ⟶ B} (c : Parameter X (coefficientBundle D (n + 1)) (Over.mk b))

/-- When the parameter itself is field-valued the comparison applies on the
curve over this field directly, without an extra fibre product. -/
def parameterMap : curve X c ⟶ Over.mk (projection X (Over.mk b)) :=
  Over.homMk (π X c) (π_projection X c)

local instance parameterAffine : IsAffineHom (centralizer X J c).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom J.X.hom›

local instance parameterSmooth : Smooth (centralizer X J c).X.hom := centralizer_smooth X J c

/-- Apply the line comparison to the actual parameter over the field. -/
def parameterComponents :
    picardComponents (Over.mk (projection X (Over.mk b))) (centralizer X J c) ≃+
      lineComponents (curve X c) := by
  have : IsFinite (parameterMap X c).left := π_finite X c
  have : Flat (parameterMap X c).left := π_flat X c
  have : LocallyOfFinitePresentation (parameterMap X c).left := π_lfp X c
  exact (units X c E).components (parameterMap X c) t L

theorem parameterComponents_class (P : Picard X J c) :
    parameterComponents X E t L c (picardClass _ _ P) =
      lineClass (curve X c) ((t _ _ (units X c E)).some.toClass L P) := rfl

end Point
end Spectral
end Langlands.Ngo.Hitchin
