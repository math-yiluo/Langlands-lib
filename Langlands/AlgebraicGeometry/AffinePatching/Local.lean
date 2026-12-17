import Langlands.AlgebraicGeometry.AffinePatching.Sections
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Local criteria for affine schemes over a base -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

namespace Langlands.AlgebraicGeometry.AffinePatching

variable {S : Scheme.{u}} {X Y Z : Over S}

/-- A family of affine opens of the base on which to check a property. -/
def Covers (C : S.AffineZariskiSite → Prop) : Prop := ∀ s : S, ∃ U, s ∈ U.1 ∧ C U

variable [IsAffineHom X.hom] [IsAffineHom Y.hom]

lemma flat_comap (a : X ⟶ Y) [Flat a.left] (U : S.AffineZariskiSite) :
    ((comap a).app (op U)).hom.Flat :=
  a.left.flat_appLE (U.2.preimage Y.hom) (U.2.preimage X.hom) _

lemma isPushout_comap {a : Z ⟶ X} {b : Z ⟶ Y}
    (h : IsPullback a.left b.left X.hom Y.hom) (U : S.AffineZariskiSite) :
    IsPushout ((scalar X).app (op U)) ((scalar Y).app (op U))
      ((comap a).app (op U)) ((comap b).app (op U)) := by
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine (X.hom ⁻¹ᵁ U.1).toScheme := U.2.preimage X.hom
  have : IsAffine (Y.hom ⁻¹ᵁ U.1).toScheme := U.2.preimage Y.hom
  have H := Scheme.Hom.isPullback_resLE h (US := U.1) (UY := Z.hom ⁻¹ᵁ U.1)
    le_rfl le_rfl (by rw [preimage, preimage, inf_idem])
  dsimp only [scalar, comap, unop_op]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
  refine (isPushout_appTop_of_isPullback H).of_iso U.1.topIso (X.hom ⁻¹ᵁ U.1).topIso
    (Y.hom ⁻¹ᵁ U.1).topIso (Z.hom ⁻¹ᵁ U.1).topIso ?_ ?_ ?_ ?_ <;>
    simp only [Scheme.Opens.topIso_hom, eqToHom_op, Scheme.Hom.map_appLE] <;>
    rw [Scheme.Hom.appTop, ← Scheme.Hom.appLE_eq_app, Scheme.Hom.resLE_appLE, Scheme.Hom.appLE_map]

variable {C : S.AffineZariskiSite → Prop}

lemma flat_of_local (hC : Covers C) (h : ∀ U, C U → ((scalar X).app (op U)).hom.Flat) :
    Flat X.hom := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Flat)
  intro s
  obtain ⟨U, hs, hU⟩ := hC s
  refine ⟨U.1, hs, ?_⟩
  have hf : Flat (Spec.map ((scalar X).app (op U))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (h U hU)
  refine (MorphismProperty.arrow_mk_iso_iff (P := @Flat) (Arrow.isoMk
    (U.2.preimage X.hom).isoSpec.symm U.2.isoSpec.symm ?_)).mp hf
  dsimp only [Arrow.mk_hom, Iso.symm_hom]
  rw [← cancel_mono U.1.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
    ← Category.assoc, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι]
  exact chart_scalar X U

omit [IsAffineHom X.hom] [IsAffineHom Y.hom] in
private lemma isIso_app {V : X.left.Opens} {W : Y.left.Opens} (a : X ⟶ Y)
    (e : V = a.left ⁻¹ᵁ W) (h : IsIso (a.left.appLE W V e.le)) : IsIso (a.left.app W) := by
  subst V
  rwa [Scheme.Hom.app_eq_appLE]

lemma isIso_of_local (a : X ⟶ Y) (hC : Covers C)
    (h : ∀ U, C U → IsIso ((comap a).app (op U))) : IsIso a.left := by
  have : IsAffineHom a.left := (IsAffineHom.comp_iff (g := Y.hom)).mp (by rw [Over.w]; infer_instance)
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro y
  obtain ⟨U, hy, hU⟩ := hC (Y.hom y)
  exact ⟨Y.hom ⁻¹ᵁ U.1, hy, (isIso_morphismRestrict_iff_isIso_app _ (U.2.preimage _)).mpr
    (isIso_app a (preimage a U.1).symm (h U hU))⟩

lemma isPullback_of_local [IsAffineHom Z.hom] (a : Z ⟶ X) (b : Z ⟶ Y) (hC : Covers C)
    (h : ∀ U, C U → IsPushout ((scalar X).app (op U)) ((scalar Y).app (op U))
      ((comap a).app (op U)) ((comap b).app (op U))) :
    IsPullback a.left b.left X.hom Y.hom := by
  let P := Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)
  have : IsAffineHom (pullback.fst X.hom Y.hom) :=
    MorphismProperty.pullback_fst _ _ ‹IsAffineHom Y.hom›
  have : IsAffineHom P.hom := inferInstanceAs (IsAffineHom (pullback.fst X.hom Y.hom ≫ X.hom))
  let p : P ⟶ X := Over.homMk (pullback.fst _ _) rfl
  let q : P ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have w : a.left ≫ X.hom = b.left ≫ Y.hom := by simp
  let c : Z ⟶ P := Over.homMk (pullback.lift a.left b.left w) (by simp [P])
  have hp : c ≫ p = a := by ext1; simp [c, p]
  have hq : c ≫ q = b := by ext1; simp [c, q]
  have : IsIso c.left := by
    refine isIso_of_local c hC fun U hU => ?_
    have H := isPushout_comap (a := p) (b := q) (.of_hasPullback _ _) U
    have e : (comap c).app (op U) = (H.isoIsPushout _ _ (h U hU)).hom := by
      apply H.hom_ext
      · rw [← NatTrans.comp_app, ← comap_comp, hp, IsPushout.inl_isoIsPushout_hom]
      · rw [← NatTrans.comp_app, ← comap_comp, hq, IsPushout.inr_isoIsPushout_hom]
    rw [e]
    infer_instance
  exact .of_iso_pullback ⟨w⟩ (asIso c.left) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end Langlands.AlgebraicGeometry.AffinePatching
