import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms
import Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Torus.CharacterMapHom

/-! # The differential of a split torus action read from its characters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.SplitChart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] (S : SplitChart R k)

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G
local instance affineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- The torus map whose character pullback corresponds to `e.symm` in the chart. -/
def torusMap (e : D.X ≃ₗ[ℤ] D.X) : S.p.toSplitPinning.torus ⟶ S.p.toSplitPinning.torus :=
  S.p.toSplitPinning.isSplitTorus.homOfCharacterMap
    (S.L.conjugate e.symm).toLinearMap.toAddMonoidHom

/-- Evaluation on any test algebra commutes with simultaneous transport of a point
and its character. In particular this applies to dual numbers. -/
theorem characterValue_torusMap (e : D.X ≃ₗ[ℤ] D.X) {A : Type r} [CommRing A] [Algebra kbar A]
    (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp A) (χ : D.X) :
    Lie.characterValue (S.L.weight (e χ)) (h ≫ (CommGroupScheme.groupHom (S.torusMap e)).hom.hom) =
      Lie.characterValue (S.L.weight χ) h := by
  rw [← Lie.characterValue_comp, torusMap, IsSplitTorus.homOfCharacterMap_comp]
  change Lie.characterValue (S.L.conjugate e.symm (S.L.weight (e χ))) h = _
  rw [S.L.conjugate_apply, LinearEquiv.symm_apply_apply]

/-- The pointwise action through `e` is the restriction of the automorphism to
the split torus as a scheme. -/
theorem inclusion_aut_eq (α : Aut (extG S.G)) (e : D.X ≃ₗ[ℤ] D.X)
    (ht : ∀ h, ∃ h', S.autPoints α (S.point h) = S.point h' ∧ ∀ χ : D.X,
      (Lie.characterValue (S.L.weight χ) h : kbar) = (Lie.characterValue (S.L.weight (e χ)) h' : kbar)) :
    S.p.toSplitPinning.inclusion ≫ α.asIso.hom =
      CommGroupScheme.groupHom (S.torusMap e) ≫ S.p.toSplitPinning.inclusion := by
  let p := S.p.toSplitPinning
  have : Smooth p.torus.toGrp.X.hom := p.isSplitTorus.smooth
  have : IsReduced p.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      kbar _ p.torus.toGrp.X.hom
  have hpoint (h : Lie.AffinePoints p.torus.toGrp kbar) : S.autPoints α (S.point h) =
      S.point (h ≫ (CommGroupScheme.groupHom (S.torusMap e)).hom.hom) := by
    obtain ⟨h', he, hval⟩ := ht h
    rw [he]
    apply congrArg S.point
    apply S.torus_ext
    intro χ
    obtain ⟨χ, rfl⟩ := e.surjective χ
    rw [S.characterValue_torusMap]
    exact Units.ext (hval χ).symm
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  let a : (algSpec (CommRingCat.of kbar)).obj
      (op (CommAlgCat.of (CommRingCat.of kbar) kbar)) ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of kbar))) :=
    Over.homMk (𝟙 _) (by simp [algSpec_obj_hom, Algebra.algebraMap_self]; rfl)
  have hz := hpoint (a ≫ z)
  simp only [autPoints, point, MulEquiv.symm_apply_apply] at hz
  have hz' := congrArg CommaMorphism.left
    ((Lie.affineBaseChangeEquiv k kbar S.G kbar).injective hz)
  apply Over.OverMorphism.ext
  simpa [a] using hz'

/-- The Lie action on toral vectors determines the action on the character
lattice after evaluation against all residue-valued linear forms. -/
theorem toral_of_aut (α : Aut (extG S.G)) (e : D.X ≃ₗ[ℤ] D.X)
    (ht : ∀ h, ∃ h', S.autPoints α (S.point h) = S.point h' ∧ ∀ χ : D.X,
      (Lie.characterValue (S.L.weight χ) h : kbar) = (Lie.characterValue (S.L.weight (e χ)) h' : kbar))
    {t : Transport R k} {v : ToralPoint D ℚ} {τ : TameOperator k}
    (hL : ∀ z, S.autLie α (S.expand z) = S.expand (t.act v τ z))
    (X : ToralPoint D kbar) (χ : D.X) : X ((t.weight τ).symm (e χ)) = X χ := by
  let p := S.p.toSplitPinning
  let Y := X.comp (t.weight τ).symm.toLinearMap
  obtain ⟨ξ, hξ, hX⟩ := S.toral X
  obtain ⟨ξ₂, hξ₂, hY⟩ := S.toral Y
  have hact : t.act v τ (X, 0) = (Y, 0) := by
    refine Prod.ext rfl (funext fun b => ?_)
    simp [Transport.act]
  have hf := hL (X, 0)
  simp only [hact, hX, hY, autLie, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hf
  have hd := (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).injective hf
  have hm := S.inclusion_aut_eq α e ht
  have hi : p.inclusion.hom.hom ≫ α.asIso.hom.hom.hom =
      (CommGroupScheme.groupHom (S.torusMap e)).hom.hom ≫ p.inclusion.hom.hom :=
    congrArg (fun f => f.hom.hom) hm
  have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  have he : ξ.val ≫ (CommGroupScheme.groupHom (S.torusMap e)).hom.hom = ξ₂.val := by
    apply (cancel_mono p.inclusion.hom.hom).mp
    rw [Category.assoc, ← hi, ← Category.assoc]
    exact congrArg (fun z => z.toMul.val) hd
  change Y (e χ) = X χ
  rw [← S.L.coordinates_apply Y, ← S.L.coordinates_apply X, hξ₂, hξ, ← he,
    S.characterValue_torusMap]

end Langlands.Endoscopy.Weighted.Facet.SplitChart
