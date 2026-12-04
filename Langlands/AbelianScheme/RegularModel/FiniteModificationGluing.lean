import WeilConjectures.Mathlib.AlgebraicGeometry.Gluing
import WeilConjectures.AlgebraicGeometry.HenselianConnectedness
import WeilConjectures.AlgebraicGeometry.SteinFactorizationAffine
import WeilConjectures.AlgebraicGeometry.SteinUniversallyClosedFactor
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Gluing a finite morphism to the identity along an open overlap -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

/-- A proper surjection with reduced target is an isomorphism if its composite
with a subsequent morphism is an isomorphism. -/
private theorem isIso_right_of_proper_surjective_left {U T S : Scheme.{u}}
    (b : U ⟶ T) (a : T ⟶ S) [IsProper b] [Surjective b] [IsReduced T]
    [IsIso (b ≫ a)] : IsIso a := by
  have : Mono b := mono_of_mono b a
  have : IsFinite b := IsFinite.of_isProper_of_locallyQuasiFinite b
  have : IsClosedImmersion b := (IsClosedImmersion.iff_isFinite_and_mono b).mpr
    ⟨inferInstance, inferInstance⟩
  have : IsIso b := isIso_of_isClosedImmersion_of_surjective b
  exact IsIso.of_isIso_comp_left b a

/-- The restriction of a morphism to the intersection of two opens is an
isomorphism if its restriction to the second open is an isomorphism. -/
theorem isIso_pullback_fst_infHomLeft {X Z : Scheme.{u}}
    (f : X ⟶ Z) (U V : Z.Opens) [IsIso (f ∣_ V)] :
    IsIso (pullback.fst (Scheme.Opens.infHomLeft U V) (f ∣_ U)) := by
  let l := Scheme.Opens.infHomLeft U V
  let r := Scheme.Opens.infHomRight U V
  let s := pullback.fst l (f ∣_ U)
  let t := pullback.snd l (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
  have h₁ : IsPullback s t (l ≫ U.ι) f :=
    (IsPullback.of_hasPullback l (f ∣_ U)).paste_vert (isPullback_morphismRestrict f U)
  have he : l ≫ U.ι = r ≫ V.ι := by simp [l, r]
  have h₂ : IsPullback s t (r ≫ V.ι) f := he ▸ h₁
  let hV := isPullback_morphismRestrict f V
  let d := hV.lift (s ≫ r) t (by simpa only [Category.assoc] using h₂.w)
  have hd : d ≫ (f ⁻¹ᵁ V).ι = t := hV.lift_snd _ _ _
  have hr : d ≫ (f ∣_ V) = s ≫ r := hV.lift_fst _ _ _
  have h₃ : IsPullback s (d ≫ (f ⁻¹ᵁ V).ι) (r ≫ V.ι) f := by rwa [hd]
  exact (IsPullback.of_bot h₃ hr.symm hV).isIso_fst_of_isIso

/-- The finite part of the affine Stein factorization restricts to an
isomorphism wherever the original proper morphism was an isomorphism. -/
theorem isIso_steinFactorization_pullback_fst {U T S S' : Scheme.{u}}
    (q : U ⟶ T) (a : T ⟶ S) (l : S' ⟶ S)
    [IsProper q] [Surjective q] [IsReduced T] [IsOpenImmersion l]
    [IsIso (pullback.fst l (q ≫ a))] : IsIso (pullback.fst l a) := by
  let t₁ := pullback.snd l (q ≫ a)
  let s₁ := pullback.fst l (q ≫ a)
  let t₂ := pullback.snd l a
  let s₂ := pullback.fst l a
  let e : pullback l (q ≫ a) ⟶ pullback l a :=
    pullback.lift s₁ (t₁ ≫ q) (by
      rw [Category.assoc]
      exact pullback.condition)
  have hs : e ≫ s₂ = s₁ := pullback.lift_fst _ _ _
  have ht : e ≫ t₂ = t₁ ≫ q := pullback.lift_snd _ _ _
  have h₁ : IsPullback (e ≫ s₂) t₁ l (q ≫ a) := by
    rw [hs]
    exact IsPullback.of_hasPullback l (q ≫ a)
  have h₂ : IsPullback e t₁ t₂ q := IsPullback.of_right h₁ ht (IsPullback.of_hasPullback l a)
  have : IsProper e := MorphismProperty.of_isPullback (P := @IsProper) h₂.flip inferInstance
  have : Surjective e := MorphismProperty.of_isPullback (P := @Surjective) h₂.flip inferInstance
  have : IsReduced (pullback l a) := isReduced_of_isOpenImmersion t₂
  have : IsIso (e ≫ s₂) := hs.symm ▸ inferInstanceAs (IsIso s₁)
  exact isIso_right_of_proper_surjective_left e s₂

set_option backward.isDefEq.respectTransparency false in
/-- Let two opens cover a scheme. A finite morphism to the first open
that becomes an isomorphism over the intersection glues to the identity on the
second open. Both specified charts are Cartesian for the resulting finite
morphism. -/
theorem exists_finite_modification_gluing {Z T : Scheme.{u}}
    (U V : Z.Opens) (hUV : U ⊔ V = ⊤) (a : T ⟶ U.toScheme) [IsFinite a]
    [IsIso (pullback.fst (Scheme.Opens.infHomLeft U V) a)] :
    ∃ (Y : Scheme.{u}) (m : Y ⟶ Z) (i : T ⟶ Y) (j : V.toScheme ⟶ Y),
      IsFinite m ∧ IsOpenImmersion i ∧ IsOpenImmersion j ∧
      IsPullback a i U.ι m ∧ IsPullback (𝟙 V.toScheme) j V.ι m := by
  let l := Scheme.Opens.infHomLeft U V
  let r := Scheme.Opens.infHomRight U V
  let γ := pullback.fst l a
  let l' := pullback.snd l a
  let r' := γ ≫ r
  have hl : γ ≫ l = l' ≫ a := pullback.condition
  have hr : γ ≫ r = r' ≫ 𝟙 _ := (Category.comp_id _).symm
  have : IsOpenImmersion l' := inferInstanceAs (IsOpenImmersion (pullback.snd l a))
  have : IsIso γ := inferInstanceAs (IsIso (pullback.fst l a))
  have : IsOpenImmersion r' := inferInstanceAs (IsOpenImmersion (γ ≫ r))
  let Y := pushout l' r'
  let i := pushout.inl l' r'
  let j := pushout.inr l' r'
  let e := pushoutOpensDesc U V
  have he : IsIso e := isIso_pushoutOpensDesc U V hUV
  let m₀ := pushout.map l' r' l r a (𝟙 V.toScheme) γ hl.symm hr.symm
  let m : Y ⟶ Z := m₀ ≫ e
  have hleft : IsPullback a i U.ι m := by
    have h₁ := isPullback_pushout_map_inl_of_isPullback l r l' r' a (𝟙 V.toScheme) γ
      hl hr (IsPullback.of_horiz_isIso ⟨hr⟩)
    have h₂ : IsPullback (𝟙 U.toScheme) (pushout.inl l r) U.ι e :=
      isPullback_inl_pushoutOpensDesc U V
    simpa only [Category.comp_id] using h₁.paste_horiz h₂
  have hright : IsPullback (𝟙 V.toScheme) j V.ι m := by
    have h₁ := isPullback_pushout_map_inr_of_isPullback l r l' r' a (𝟙 V.toScheme) γ
      hl hr (IsPullback.of_hasPullback l a)
    have h₂ : IsPullback (𝟙 V.toScheme) (pushout.inr l r) V.ι e :=
      isPullback_inr_pushoutOpensDesc U V
    simpa only [Category.comp_id] using h₁.paste_horiz h₂
  have hfin : IsFinite m := by
    let O := Z.openCoverOfIsOpenCover (fun b : Bool ↦ cond b U V) (by
      change (⨆ b : Bool, cond b U V) = ⊤
      simpa only [iSup_bool_eq, Bool.cond_false, Bool.cond_true, sup_comm] using hUV)
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite.{u}) (f := m) O).2 fun b ↦ ?_
    cases b
    · change IsFinite (pullback.snd m V.ι)
      rw [← hright.flip.isoPullback_inv_snd]
      infer_instance
    · change IsFinite (pullback.snd m U.ι)
      rw [← hleft.flip.isoPullback_inv_snd]
      infer_instance
  exact ⟨Y, m, i, j, hfin, inferInstance, inferInstance, hleft, hright⟩

/-- A morphism to the base of a modification lifts when its restriction
over the finite chart lifts. Over the identity chart the lift is determined by
the original morphism. -/
theorem exists_lift_to_glued_modification {X Z Y T : Scheme.{u}}
    (f : X ⟶ Z) (U V : Z.Opens) (hUV : U ⊔ V = ⊤)
    {a : T ⟶ U.toScheme} {m : Y ⟶ Z} {i : T ⟶ Y} {j : V.toScheme ⟶ Y}
    [IsOpenImmersion j]
    (hleft : IsPullback a i U.ι m) (hright : IsPullback (𝟙 V.toScheme) j V.ι m)
    (q : (f ⁻¹ᵁ U).toScheme ⟶ T) (hq : q ≫ a = f ∣_ U) :
    ∃ b : X ⟶ Y, b ≫ m = f ∧ (f ⁻¹ᵁ U).ι ≫ b = q ≫ i ∧
      IsPullback (f ∣_ V) (f ⁻¹ᵁ V).ι j b := by
  let A := f ⁻¹ᵁ U
  let B := f ⁻¹ᵁ V
  let l := Scheme.Opens.infHomLeft A B
  let r := Scheme.Opens.infHomRight A B
  let α := q ≫ i
  let β := (f ∣_ V) ≫ j
  have hα : α ≫ m = A.ι ≫ f := by
    rw [show α = q ≫ i from rfl, Category.assoc, ← hleft.w, ← Category.assoc, hq,
      morphismRestrict_ι]
  have hβ : β ≫ m = B.ι ≫ f := by
    have hj : j ≫ m = V.ι := by simpa using hright.w.symm
    rw [show β = (f ∣_ V) ≫ j from rfl, Category.assoc, hj, morphismRestrict_ι]
  have hcompat : l ≫ α = r ≫ β := by
    have hι : r ≫ B.ι = l ≫ A.ι := by simp [l, r]
    have h : (r ≫ (f ∣_ V)) ≫ V.ι = (l ≫ α) ≫ m := by
      rw [Category.assoc, morphismRestrict_ι, Category.assoc, hα,
        ← Category.assoc, ← Category.assoc, hι]
    let d := hright.lift (r ≫ (f ∣_ V)) (l ≫ α) h
    have hd : d = r ≫ (f ∣_ V) := by simpa using hright.lift_fst _ _ h
    exact (hright.lift_snd _ _ h).symm.trans (congrArg (fun t ↦ t ≫ j) hd)
  let e := pushoutOpensDesc A B
  have : IsIso e := isIso_pushoutOpensDesc A B
    (by change f ⁻¹ᵁ U ⊔ f ⁻¹ᵁ V = ⊤; rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top])
  let b := inv e ≫ pushout.desc α β hcompat
  have he₁ : pushout.inl l r ≫ e = A.ι := inl_pushoutOpensDesc A B
  have he₂ : pushout.inr l r ≫ e = B.ι := inr_pushoutOpensDesc A B
  have heb : e ≫ b = pushout.desc α β hcompat := by
    rw [show b = inv e ≫ pushout.desc α β hcompat from rfl, IsIso.hom_inv_id_assoc]
  have hb₁ : A.ι ≫ b = α := by
    rw [← he₁, Category.assoc, heb, pushout.inl_desc]
  have hb₂ : B.ι ≫ b = β := by
    rw [← he₂, Category.assoc, heb, pushout.inr_desc]
  have hb : b ≫ m = f := by
    rw [← cancel_epi e]
    apply pushout.hom_ext
    · rw [← Category.assoc, he₁, ← Category.assoc, hb₁, hα, ← Category.assoc, he₁]
    · rw [← Category.assoc, he₂, ← Category.assoc, hb₂, hβ, ← Category.assoc, he₂]
  refine ⟨b, hb, hb₁, IsOpenImmersion.isPullback _ _ _ _ hb₂ ?_⟩
  have hpre : m ⁻¹ᵁ V = j.opensRange := by
    ext t
    change t ∈ m ⁻¹' (V : Set Z) ↔ t ∈ Set.range j
    rw [← hright.flip.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.range_comp, Set.range_eq_univ.mpr hright.flip.isoPullback.hom.surjective,
      Set.image_univ, IsOpenImmersion.range_pullbackFst V.ι m, Scheme.Opens.opensRange_ι]
    rfl
  rw [← hpre, ← Scheme.Hom.comp_preimage, hb, Scheme.Opens.opensRange_ι]

end Langlands.AbelianScheme
