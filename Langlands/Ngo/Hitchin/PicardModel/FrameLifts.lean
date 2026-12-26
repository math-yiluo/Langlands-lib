import Langlands.Ngo.Hitchin.PicardModel.FrameDetermines
import Langlands.GroupScheme.CocycleFppfDescent

/-! # Reductions with a frame along a shallower mark -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.CongruenceLift
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S Z Z' : Scheme.{u}}

private theorem flat_tensor (U T : Over S) [Flat U.hom] [Flat T.hom] :
    Flat (U ⊗ T).hom := by rw [Over.tensorObj_hom]; infer_instance

private theorem effectiveEpi_fst (T U : Over S) [Flat U.hom] [Surjective U.hom]
    [LocallyOfFinitePresentation U.hom] : EffectiveEpi (fst T U).left := by
  change EffectiveEpi (Limits.pullback.fst T.hom U.hom)
  infer_instance

private theorem agree_up {U W : Scheme.{u}} {z : Z ⟶ S} {b : U ⟶ S} {w : W ⟶ U}
    {K : Over S} {T : Over U} {x y : (Over.map b).obj T ⟶ K} {l : W ⟶ Z}
    (hp : IsPullback l w z b)
    (h : Agree w ((Over.mapPullbackAdj b).homEquiv T K x)
      ((Over.mapPullbackAdj b).homEquiv T K y)) : Agree z x y := by
  intro D g a ha
  have hg : g.left ≫ T.hom ≫ b = D.hom := Over.w g
  let g' : Over.mk (g.left ≫ T.hom) ⟶ T := Over.homMk g.left rfl
  let a' : D.left ⟶ W := hp.lift a (g.left ≫ T.hom) (by rw [ha, Category.assoc, hg])
  have h1 := h g' a' (hp.lift_snd _ _ _)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left] at h1
  have h2 := ((Over.mapPullbackAdj b).homEquiv _ K).injective h1
  let c : D ⟶ (Over.map b).obj (Over.mk (g.left ≫ T.hom)) :=
    Over.homMk (𝟙 D.left) (by
      change 𝟙 _ ≫ (g.left ≫ T.hom) ≫ b = D.hom
      rw [Category.id_comp, Category.assoc, hg])
  have hc : g = c ≫ (Over.map b).map g' := by
    apply Over.OverMorphism.ext
    exact (Category.id_comp g.left).symm
  rw [hc, Category.assoc, Category.assoc, h2]

/-- Unique congruence lifting survives flat base change, for the mark obtained
by base change. -/
theorem Lifting.pullback {U W : Scheme.{u}} {z : Z ⟶ S} {b : U ⟶ S} [Flat b] {w : W ⟶ U}
    {J K : Over S} {i : J ⟶ K} (h : Lifting z i) {l : W ⟶ Z} (hp : IsPullback l w z b) :
    Lifting w ((Over.pullback b).map i) := by
  intro T _ y e hy
  have : Flat ((Over.map b).obj T).hom := by
    change Flat (T.hom ≫ b)
    infer_instance
  obtain ⟨p, hp', hu⟩ := h ((Over.map b).obj T) (((Over.mapPullbackAdj b).homEquiv T K).symm y)
    (((Over.mapPullbackAdj b).homEquiv T J).symm e) (by
      apply agree_up hp
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hy)
  refine ⟨(Over.mapPullbackAdj b).homEquiv T J p, ?_, fun q hq => ?_⟩
  · dsimp only
    rw [← Adjunction.homEquiv_naturality_right, hp', Equiv.apply_symm_apply]
  · rw [← Equiv.symm_apply_eq]
    apply hu
    rw [← Adjunction.homEquiv_naturality_right_symm, hq]

/-- Correct sections of the second reduction by the unique group elements
lifting their discrepancy with sections of the first. -/
theorem iso_of_adapted {U : Over S} [Flat U.hom] [Surjective U.hom]
    [LocallyOfFinitePresentation U.hom] {z : Z ⟶ S} {G H : GroupScheme S} [Flat G.X.hom]
    {φ : G ⟶ H} (h : Lifting z φ.hom.hom) {P R : FppfTorsor G} {Q : FppfTorsor H}
    (a : Along φ P Q) (b : Along φ R Q) (m : Over.mk z ⟶ Q.X) (p : U ⟶ P.X) (r : U ⟶ R.X)
    (hp : ∀ ⦃D : Over S⦄ (g : D ⟶ U) (c : D ⟶ Over.mk z), g ≫ p ≫ a.hom = c ≫ m)
    (hr : ∀ ⦃D : Over S⦄ (g : D ⟶ U) (c : D ⟶ Over.mk z), g ≫ r ≫ b.hom = c ≫ m) :
    Nonempty (P ≅ R) := by
  let d := Q.difference (r ≫ b.hom) (p ≫ a.hom)
  have hd : Agree z d ((1 : U ⟶ G.X) ≫ φ.hom.hom) := by
    intro D g w hw
    let c : D ⟶ Over.mk z := Over.homMk w hw
    rw [MonObj.one_comp, MonObj.comp_one, Q.comp_difference, hr g c, hp g c]
    exact Q.difference_eq (one_smul _ _)
  obtain ⟨v, hv, _⟩ := h U d 1 hd
  apply iso_of_local h a b p (v • r)
  rw [b.equivariant, hv]
  exact (Q.difference_smul _ _).symm

section Adapted

variable {G H : GroupScheme S} [IsAffineHom G.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
  (φ : G ⟶ H)

/-- A torsor with a frame along a closed mark has a reduction along `φ` with
sections over an fppf cover whose images extend the frame. -/
theorem lift_adapted {z' : Z' ⟶ S} [IsClosedImmersion z'] (hl : Lifting z' φ.hom.hom)
    (Q : FppfTorsor H) [QuasiCompact Q.X.hom] (m : Over.mk z' ⟶ Q.X) :
    ∃ (P : FppfTorsor G) (a : Along φ P Q) (U : Over S) (_ : Flat U.hom)
      (_ : LocallyOfFinitePresentation U.hom) (_ : Surjective U.hom) (u : U ⟶ P.X),
      ∀ ⦃D : Over S⦄ (g : D ⟶ U) (c : D ⟶ Over.mk z'), g ≫ u ≫ a.hom = c ≫ m := by
  have : Smooth Q.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul H Q.X
    Q.flat Q.surjective inferInstance Q.isIso_leftSMul
  obtain ⟨U, _, _, _, pt, hpt⟩ := extends_of_smooth z' Q.X m
  have : Flat (U ⊗ U).hom := flat_tensor _ _
  have : Flat (U ⊗ (U ⊗ U)).hom := by
    have : Flat (U ⊗ U).hom := flat_tensor _ _
    exact flat_tensor _ _
  -- the transition cocycle of the extended frame
  let g₀ : U ⊗ U ⟶ H.X := Q.difference (snd U U ≫ pt) (fst U U ≫ pt)
  have hg₀ {V : Over S} (a b : V ⟶ U) :
      CartesianMonoidalCategory.lift a b ≫ g₀ = Q.difference (b ≫ pt) (a ≫ pt) := by
    rw [Q.comp_difference, lift_snd_assoc, lift_fst_assoc]
  have hd : Agree z' g₀ ((1 : U ⊗ U ⟶ G.X) ≫ φ.hom.hom) := by
    intro D g w hw
    let c : D ⟶ Over.mk z' := Over.homMk w hw
    rw [MonObj.one_comp, MonObj.comp_one, Q.comp_difference, ← Category.assoc,
      ← Category.assoc, hpt _ c, hpt _ c]
    exact Q.difference_eq (one_smul _ _)
  obtain ⟨ξ₀, hξ₀, -⟩ := hl (U ⊗ U) g₀ 1 hd
  -- the lifted cocycle
  have key : CartesianMonoidalCategory.lift (fst U (U ⊗ U)) (snd U (U ⊗ U) ≫ snd U U) ≫ ξ₀ =
      (CartesianMonoidalCategory.lift (fst U (U ⊗ U)) (snd U (U ⊗ U) ≫ fst U U) ≫ ξ₀) *
        (CartesianMonoidalCategory.lift (snd U (U ⊗ U) ≫ fst U U) (snd U (U ⊗ U) ≫ snd U U) ≫ ξ₀) := by
    apply hl.inj
    dsimp only
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, hξ₀, hg₀, hg₀, hg₀]
    apply Q.difference_eq
    rw [mul_smul, Q.difference_smul, Q.difference_smul]
  let ξ : Cocycle G U :=
    { toFun := fun a b => CartesianMonoidalCategory.lift a b ≫ ξ₀
      naturality := fun t a b => by rw [← comp_lift, Category.assoc]
      cocycle := fun {V} a b c => by
        have e := congrArg (fun k => CartesianMonoidalCategory.lift a (CartesianMonoidalCategory.lift b c) ≫ k) key
        simp only [MonObj.comp_mul, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_fst,
          lift_snd] at e
        exact e }
  have hξ {V : Over S} (a b : V ⟶ U) : ξ.toFun a b ≫ φ.hom.hom =
      Q.difference (b ≫ pt) (a ≫ pt) := by
    change (CartesianMonoidalCategory.lift a b ≫ ξ₀) ≫ φ.hom.hom = _
    rw [Category.assoc, hξ₀, hg₀]
  obtain ⟨P, u, hu⟩ := CocycleFppfDescent.exists_torsor ξ
  -- the map to `Q`, descended from the trivialization over the cover
  have := effectiveEpi_fst P.X U
  let e : P.X ⊗ U ⟶ Q.X :=
    (P.difference (snd P.X U ≫ u) (fst P.X U) ≫ φ.hom.hom) • (snd P.X U ≫ pt)
  have he {V : Over S} (c : V ⟶ P.X ⊗ U) : c ≫ e =
      (P.difference ((c ≫ snd P.X U) ≫ u) (c ≫ fst P.X U) ≫ φ.hom.hom) •
        ((c ≫ snd P.X U) ≫ pt) := by
    rw [ModObj.comp_smul, ← Category.assoc c, P.comp_difference]
    simp only [Category.assoc]
  have hcon {V : Over S} (x : V ⟶ P.X) (a₁ a₂ : V ⟶ U) :
      (P.difference (a₁ ≫ u) x ≫ φ.hom.hom) • (a₁ ≫ pt) =
        (P.difference (a₂ ≫ u) x ≫ φ.hom.hom) • (a₂ ≫ pt) := by
    have h₂ : P.difference (a₂ ≫ u) x = P.difference (a₁ ≫ u) x * ξ.toFun a₁ a₂ := by
      apply P.difference_eq
      rw [mul_smul, hu, P.difference_smul]
    rw [h₂, MonObj.mul_comp, mul_smul, hξ, Q.difference_smul]
  obtain ⟨f, hf⟩ := CocycleTorsor.exists_desc (fst P.X U) e (fun {V} c₁ c₂ h => by
    rw [he, he, h]
    exact hcon _ _ _)
  have hfx {V : Over S} (x : V ⟶ P.X) (a : V ⟶ U) :
      x ≫ f = (P.difference (a ≫ u) x ≫ φ.hom.hom) • (a ≫ pt) := by
    have h := congrArg (fun k => CartesianMonoidalCategory.lift x a ≫ k) hf
    simp only [he, ← Category.assoc, lift_fst, lift_snd] at h
    exact h
  have hupt {V : Over S} (a : V ⟶ U) : (a ≫ u) ≫ f = a ≫ pt := by
    rw [hfx (a ≫ u) a, P.difference_eq (one_smul _ _), MonObj.one_comp, one_smul]
  let A : Along φ P Q :=
    { hom := f
      equivariant := fun {V} h x => by
        have := effectiveEpi_fst V U
        apply CocycleTorsor.hom_ext_of_effectiveEpi (fst V U)
        rw [← Category.assoc, ModObj.comp_smul, hfx _ (snd V U), ModObj.comp_smul,
          ← Category.assoc (fst V U) x f, hfx _ (snd V U)]
        have hdiff : P.difference (snd V U ≫ u) ((fst V U ≫ h) • (fst V U ≫ x)) =
            (fst V U ≫ h) * P.difference (snd V U ≫ u) (fst V U ≫ x) := by
          apply P.difference_eq
          rw [mul_smul, P.difference_smul]
        rw [hdiff, MonObj.mul_comp, mul_smul, Category.assoc] }
  refine ⟨P, A, U, ‹_›, ‹_›, ‹_›, u, fun D g c => ?_⟩
  change g ≫ u ≫ f = c ≫ m
  rw [← Category.assoc, hupt, hpt]

end Adapted

section Curve

open Framing

variable {k : Type u} [Field k]

private theorem mark_isPullback {X Z : Over (Spec (.of k))} (z : Z ⟶ X)
    (S : Over (Spec (.of k))) :
    IsPullback (Limits.pullback.snd S.hom Z.hom) ((baseMarks z).obj S).hom z.left
      (family X S).hom := by
  refine IsPullback.of_bot (v₂₁ := Limits.pullback.fst S.hom X.hom) (v₂₂ := X.hom)
    (h₃₁ := S.hom) ?_ ?_ (IsPullback.of_hasPullback S.hom X.hom).flip
  · have h1 : ((baseMarks z).obj S).hom ≫ Limits.pullback.fst S.hom X.hom =
        Limits.pullback.fst S.hom Z.hom := Limits.pullback.lift_fst _ _ _
    rw [h1, Over.w z]
    exact (IsPullback.of_hasPullback S.hom Z.hom).flip
  · exact (Limits.pullback.lift_snd _ _ _).symm

/-- Unique congruence lifting along a closed mark of the curve gives, in every
family, reductions with sections over an fppf cover extending the frame. -/
theorem coverLifts {X Z : Over (Spec (.of k))} (z : Z ⟶ X) [IsClosedImmersion z.left]
    {J K : CommGroupScheme X.left} [IsAffineHom J.X.hom] [Smooth J.X.hom]
    [IsAffineHom K.X.hom] [Smooth K.X.hom] (i : J ⟶ K)
    (h : Lifting z.left (CommGroupScheme.groupHom i).hom.hom) :
    MarkedReduction.CoverLifts z i := by
  intro S Q m
  let b := (family X S).hom
  have : Flat b := inferInstanceAs (Flat (Limits.pullback.snd S.hom X.hom))
  have hl := h.pullback (mark_isPullback z S)
  have : IsClosedImmersion ((baseMarks z).obj S).hom :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      (mark_isPullback z S) (inferInstance : IsClosedImmersion z.left)
  let G := (GroupScheme.baseChange b).obj J.toGrp
  let H := (GroupScheme.baseChange b).obj K.toGrp
  have : IsAffineHom G.X.hom := MorphismProperty.pullback_snd _ _ ‹IsAffineHom J.X.hom›
  have : Smooth G.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd J.X.hom b))
  have : Smooth H.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd K.X.hom b))
  have : IsAffineHom Q.X.hom := Q.affine
  obtain ⟨P, a, U, _, _, _, u, hu⟩ :=
    lift_adapted ((GroupScheme.baseChange b).map (CommGroupScheme.groupHom i)) hl Q m
  exact ⟨P, a, U, ‹_›, ‹_›, ‹_›, u, hu⟩

/-- Unique congruence lifting along a closed mark of the curve compares a
reduction with adapted sections and a reduction with a compatible frame. -/
theorem adaptedDetermines {X Z : Over (Spec (.of k))} (z : Z ⟶ X) [IsClosedImmersion z.left]
    {J K : CommGroupScheme X.left} [Smooth J.X.hom] [IsAffineHom J.X.hom] (i : J ⟶ K)
    (h : Lifting z.left (CommGroupScheme.groupHom i).hom.hom) :
    MarkedReduction.AdaptedDetermines z i := by
  intro Q P R a b m U _ _ _ p hp n hn
  have := R.affine
  have : Smooth R.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul J.toGrp R.X
    R.flat R.surjective inferInstance R.isIso_leftSMul
  obtain ⟨U', _, _, _, r, hr⟩ := extends_of_smooth z.left R.X n
  have : Flat (U ⊗ U').hom := by rw [Over.tensorObj_hom]; infer_instance
  have : LocallyOfFinitePresentation (U ⊗ U').hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Surjective (U ⊗ U').hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Flat J.toGrp.X.hom := inferInstanceAs (Flat J.X.hom)
  refine iso_of_adapted h a b m (fst U U' ≫ p) (snd U U' ≫ r) (fun D g c => ?_)
    (fun D g c => ?_)
  · rw [Category.assoc, ← Category.assoc g]
    exact hp (g ≫ fst U U') c
  · rw [Category.assoc, ← Category.assoc g, ← Category.assoc, hr (g ≫ snd U U') c,
      Category.assoc, hn]

end Curve

end Langlands.Ngo.Hitchin.CongruenceLift
