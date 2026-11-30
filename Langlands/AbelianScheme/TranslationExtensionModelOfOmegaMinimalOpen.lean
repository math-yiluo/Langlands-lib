import Langlands.AbelianScheme.OmegaMinimalOpenStatement
import Langlands.AbelianScheme.WeakNeronMappingPropertyOfLifting
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Noetherian

/-! # A model with the translation extension property from an open part of a weak Néron model

`TranslationExtensionModelStatement` follows from `OmegaMinimalOpenStatement`: the open
subscheme `U` of the weak Néron model `W` given by the latter is the required model.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.OmegaMinimalOpen

open NeronModelInfra

section DVR

variable (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- The image of the point of `Spec K` in `Spec R` is not the closed point. -/
theorem specGenericFibreInclusion_base_ne_closedPoint (x : Spec (CommRingCat.of K)) :
    (specGenericFibreInclusion R K).base x ≠ IsLocalRing.closedPoint R := by
  intro h
  have hcomap : ((specGenericFibreInclusion R K).base x).asIdeal =
      Ideal.comap (algebraMap R K) x.asIdeal := rfl
  have hx : x.asIdeal = ⊥ := by
    have := x.isPrime
    exact Ideal.eq_bot_of_prime x.asIdeal
  have hid : ((specGenericFibreInclusion R K).base x).asIdeal = ⊥ := by
    rw [hcomap, hx, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)
  rw [h] at hid
  exact IsDiscreteValuationRing.not_isField R
    ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr hid)

end DVR

section GenericFibre

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable (W : Over (Spec (CommRingCat.of R))) (U : W.left.Opens)

/-- The morphism of generic fibres induced by the inclusion of an open subscheme `U` of `W`. -/
def genericFibreInclusion :
    (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk (U.ι ≫ W.hom)) ⟶
      (Over.pullback (specGenericFibreInclusion R K)).obj W :=
  Over.homMk (pullback.map (U.ι ≫ W.hom) (specGenericFibreInclusion R K) W.hom
    (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _) (by simp) (by simp))
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

@[reassoc (attr := simp)]
theorem genericFibreInclusion_left_fst :
    (genericFibreInclusion R K W U).left ≫ pullback.fst W.hom (specGenericFibreInclusion R K) =
      pullback.fst (U.ι ≫ W.hom) (specGenericFibreInclusion R K) ≫ U.ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem genericFibreInclusion_left_snd :
    (genericFibreInclusion R K W U).left ≫ pullback.snd W.hom (specGenericFibreInclusion R K) =
      pullback.snd (U.ι ≫ W.hom) (specGenericFibreInclusion R K) :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

instance : IsOpenImmersion (genericFibreInclusion R K W U).left :=
  inferInstanceAs (IsOpenImmersion (pullback.map (U.ι ≫ W.hom) (specGenericFibreInclusion R K)
    W.hom (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)))

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- If `U` contains every point of `W` over the generic point of `Spec R`, then `U` and `W`
have the same generic fibre. -/
theorem isIso_genericFibreInclusion
    (hU : ∀ w : W.left, W.hom.base w ≠ IsLocalRing.closedPoint R → w ∈ U) :
    IsIso (genericFibreInclusion R K W U) := by
  have : IsIso (genericFibreInclusion R K W U).left := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
    have hx : (pullback.fst W.hom (specGenericFibreInclusion R K)).base x ∈ U := by
      apply hU
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact specGenericFibreInclusion_base_ne_closedPoint R K _
    have hr := Scheme.Pullback.range_map (U.ι ≫ W.hom) (specGenericFibreInclusion R K) W.hom
      (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hmem : x ∈ Set.range (pullback.map (U.ι ≫ W.hom) (specGenericFibreInclusion R K) W.hom
        (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)) := by
      rw [hr]
      refine ⟨?_, ?_⟩
      · show _ ∈ Set.range U.ι
        rw [Scheme.Opens.range_ι]
        exact hx
      · exact ⟨_, rfl⟩
    exact hmem
  have : IsIso ((Over.forget _).map (genericFibreInclusion R K W U)) := this
  exact isIso_of_reflects_iso _ (Over.forget _)

end GenericFibre

section Translation

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable (B : AbelianScheme (Spec (CommRingCat.of K))) (W : Over (Spec (CommRingCat.of R)))
  (U : W.left.Opens) (e : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj W)
  {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))
  (a : (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk z) ⟶ B.X)

/-- The translation `(z, x) ↦ e (a(z) · e⁻¹(x))` on the generic fibre of `Z ×_R U`, as a
morphism over `Spec K` to the generic fibre of `W`. -/
def translationGeneric :
    SchemeHomOver
      (pullback.snd (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K))
      (pullback.snd W.hom (specGenericFibreInclusion R K)) :=
  ⟨(lift
      (Over.homMk
          (U := Over.mk (pullback.snd (pullback.fst z (U.ι ≫ W.hom) ≫ z)
            (specGenericFibreInclusion R K)))
          (V := (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk z))
          (pullback.lift
            (pullback.fst (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K) ≫
              pullback.fst z (U.ι ≫ W.hom))
            (pullback.snd (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K))
            (by simpa only [Over.mk_hom, Category.assoc] using pullback.condition))
          (pullback.lift_snd _ _ _) ≫ a)
      (Over.homMk
          (U := Over.mk (pullback.snd (pullback.fst z (U.ι ≫ W.hom) ≫ z)
            (specGenericFibreInclusion R K)))
          (V := (Over.pullback (specGenericFibreInclusion R K)).obj W)
          (pullback.lift
            (pullback.fst (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K) ≫
              pullback.snd z (U.ι ≫ W.hom) ≫ U.ι)
            (pullback.snd (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K))
            (by
              simp only [Category.assoc]
              rw [← pullback.condition]
              simpa only [Category.assoc] using pullback.condition))
          (pullback.lift_snd _ _ _) ≫ e.inv)
    ≫ μ[B.X] ≫ e.hom).left, Over.w _⟩

/-- The extension property of the weak Néron mapping property for `translationGeneric`,
restated on `S`-valued points over `Spec K`. -/
theorem testPoint_of_genericFibreRestrict (V : (pullback z (U.ι ≫ W.hom)).Opens)
    (v : SchemeHomOver (V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z) W.hom)
    (h : (genericFibreRestrict R K W.hom (V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z) v).1 =
      pullback.map (V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K)
          (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (translationGeneric R K B W U e z a).1)
    (S : Scheme.{u}) (k : S ⟶ Spec (CommRingCat.of K)) (p : S ⟶ V.toScheme)
    (hp : p ≫ V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z = k ≫ specGenericFibreInclusion R K) :
    p ≫ v.1 =
      (lift
          (Over.homMk (U := Over.mk k)
              (V := (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk z))
              (pullback.lift (p ≫ V.ι ≫ pullback.fst z (U.ι ≫ W.hom)) k
                (by simpa only [Over.mk_hom, Category.assoc] using hp))
              (pullback.lift_snd _ _ _) ≫ a)
          (Over.homMk (U := Over.mk k)
              (V := (Over.pullback (specGenericFibreInclusion R K)).obj W)
              (pullback.lift (p ≫ V.ι ≫ pullback.snd z (U.ι ≫ W.hom) ≫ U.ι) k
                (by
                  simp only [Category.assoc]
                  rw [← pullback.condition]
                  simpa only [Category.assoc] using hp))
              (pullback.lift_snd _ _ _) ≫ e.inv)
        ≫ μ[B.X] ≫ e.hom).left ≫ pullback.fst W.hom (specGenericFibreInclusion R K) := by
  have h1 : p ≫ v.1 = pullback.lift p k hp ≫
      (genericFibreRestrict R K W.hom (V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z) v).1 ≫
        pullback.fst W.hom (specGenericFibreInclusion R K) := by
    rw [genericFibreRestrict_coe_comp_fst, pullback.lift_fst_assoc]
  rw [h1, h]
  let Q : Over.mk k ⟶ Over.mk (pullback.snd (pullback.fst z (U.ι ≫ W.hom) ≫ z)
      (specGenericFibreInclusion R K)) :=
    Over.homMk (pullback.lift (p ≫ V.ι) k (by simpa only [Category.assoc] using hp))
      (pullback.lift_snd _ _ _)
  have hQ : pullback.lift p k hp ≫
      pullback.map (V.ι ≫ pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K)
        (pullback.fst z (U.ι ≫ W.hom) ≫ z) (specGenericFibreInclusion R K) V.ι (𝟙 _) (𝟙 _)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) =
      Q.left := by
    apply pullback.hom_ext <;> simp [-specGenericFibreInclusion_eq, Q, pullback.map]
  rw [← Category.assoc, ← Category.assoc, hQ]
  simp only [translationGeneric]
  rw [← Over.comp_left, comp_lift_assoc, ← Category.assoc Q, ← Category.assoc Q]
  congr 5
  · ext
    apply pullback.hom_ext <;> simp [-specGenericFibreInclusion_eq, Q]
  · ext
    apply pullback.hom_ext <;> simp [-specGenericFibreInclusion_eq, Q]

end Translation

/-- A morphism whose composite with an open immersion is flat is flat. -/
theorem flat_of_comp_isOpenImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion g] (h : Flat (f ≫ g)) : Flat f := by
  have := instHasOfPostcompPropertySchemeIsOpenImmersionOfIsStableUnderBaseChange.{u} @Flat
  exact MorphismProperty.of_postcomp (W := @Flat) (W' := @IsOpenImmersion) f g ‹_› h

section Transport

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
  (B : AbelianScheme (Spec (CommRingCat.of K))) (W : Over (Spec (CommRingCat.of R)))
  (U : W.left.Opens) (e₀ : B.X ≅ (Over.pullback (specGenericFibreInclusion R K)).obj W)
  [IsIso (genericFibreInclusion R K W U)]

/-- The inverse of the isomorphism of generic fibres `U_K ⟶ W_K`, followed by the projection
`U_K ⟶ U` and the inclusion `U ⟶ W`, is the projection `W_K ⟶ W`. -/
theorem inv_genericFibreInclusion_left_fst :
    (inv (genericFibreInclusion R K W U)).left ≫
        pullback.fst (Over.mk (U.ι ≫ W.hom)).hom (specGenericFibreInclusion R K) ≫ U.ι =
      pullback.fst W.hom (specGenericFibreInclusion R K) := by
  calc (inv (genericFibreInclusion R K W U)).left ≫
        pullback.fst (Over.mk (U.ι ≫ W.hom)).hom (specGenericFibreInclusion R K) ≫ U.ι
      = (inv (genericFibreInclusion R K W U)).left ≫ (genericFibreInclusion R K W U).left ≫
          pullback.fst W.hom (specGenericFibreInclusion R K) := by
        rw [genericFibreInclusion_left_fst]
        rfl
    _ = pullback.fst W.hom (specGenericFibreInclusion R K) := by
        rw [← Category.assoc, ← Over.comp_left, IsIso.inv_hom_id, Over.id_left,
          Category.id_comp]

/-- Transport of the translation formula along the isomorphism of generic fibres of `U`
and `W`. -/
theorem translation_transport {Y : Over (Spec (CommRingCat.of K))} (A : Y ⟶ B.X)
    (Q : Y ⟶ (Over.pullback (specGenericFibreInclusion R K)).obj (Over.mk (U.ι ≫ W.hom))) :
    (lift A (Q ≫ (e₀ ≪≫ (asIso (genericFibreInclusion R K W U)).symm).inv) ≫ μ[B.X] ≫
          (e₀ ≪≫ (asIso (genericFibreInclusion R K W U)).symm).hom).left ≫
        pullback.fst (Over.mk (U.ι ≫ W.hom)).hom (specGenericFibreInclusion R K) ≫ U.ι =
      (lift A ((Q ≫ genericFibreInclusion R K W U) ≫ e₀.inv) ≫ μ[B.X] ≫ e₀.hom).left ≫
        pullback.fst W.hom (specGenericFibreInclusion R K) := by
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, Over.comp_left]
  rw [inv_genericFibreInclusion_left_fst]

end Transport

/-- `OmegaMinimalOpenStatement` implies `TranslationExtensionModelStatement`: the open
subscheme `U` of the weak Néron model given by the former, viewed as an `R`-scheme, is a
model with the translation extension property. -/
theorem translationExtensionModelStatement_of_omegaMinimalOpenStatement
    (H : OmegaMinimalOpenStatement.{u}) : TranslationExtensionModelStatement.{u} := by
  intro R K _ _ _ _ _ _ B W hsm hsep hlft hqc he hW
  obtain ⟨e₀⟩ := he
  obtain ⟨U, hgen, ⟨w₀, hw₀U, hw₀⟩, hU⟩ := H R K B W hsm hsep hlft hqc e₀ hW
  have := hsm
  have := hsep
  have := hlft
  have := hqc
  have := isIso_genericFibreInclusion R K W U hgen
  have hXsm : Smooth (Over.mk (U.ι ≫ W.hom)).hom := inferInstanceAs (Smooth (U.ι ≫ W.hom))
  refine ⟨Over.mk (U.ι ≫ W.hom), e₀ ≪≫ (asIso (genericFibreInclusion R K W U)).symm, hXsm,
    inferInstanceAs (IsSeparated (U.ι ≫ W.hom)),
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ W.hom)), ?_, ?_, ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian W.hom
    exact inferInstanceAs (QuasiCompact (U.ι ≫ W.hom))
  · refine ⟨fun s => ?_⟩
    by_cases hs : s = IsLocalRing.closedPoint R
    · refine ⟨⟨w₀, hw₀U⟩, ?_⟩
      rw [hs]
      exact hw₀
    · obtain ⟨x, rfl⟩ := WeakNeronLifting.mem_range_of_ne_closedPoint R K s hs
      let q := (η[B.X] ≫ e₀.hom).left
      have hq : q ≫ pullback.snd W.hom (specGenericFibreInclusion R K) = 𝟙 _ :=
        Over.w (η[B.X] ≫ e₀.hom)
      let w := (pullback.fst W.hom (specGenericFibreInclusion R K)).base (q.base x)
      have hw : W.hom.base w = (specGenericFibreInclusion R K).base x := by
        simp only [w]
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
          ← Scheme.Hom.comp_apply q, hq]
        rfl
      have hwU : w ∈ U := hgen w (hw ▸ specGenericFibreInclusion_base_ne_closedPoint R K x)
      exact ⟨⟨w, hwU⟩, hw⟩
  · intro Z z hz a
    have := hz
    obtain ⟨V, v, hV₁, hV₂, hV₃⟩ := hW (pullback z (Over.mk (U.ι ≫ W.hom)).hom)
      (pullback.fst z (Over.mk (U.ι ≫ W.hom)).hom ≫ z) inferInstance
      (translationGeneric R K B W U e₀ z a)
    have hform := testPoint_of_genericFibreRestrict R K B W U e₀ z a V v hV₃
    obtain ⟨hland, hflat⟩ := hU Z z hz a V v hform
    have hrange : Set.range v.1 ⊆ Set.range U.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hland y
    let t₁ : V.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι v.1 hrange
    have ht₁ : t₁ ≫ U.ι = v.1 := IsOpenImmersion.lift_fac _ _ _
    refine ⟨V, ⟨t₁, ?_⟩, hV₁, hV₂, ?_, ?_⟩
    · change t₁ ≫ U.ι ≫ W.hom = _
      rw [← Category.assoc, ht₁, v.2]
    · let m : pullback z (Over.mk (U.ι ≫ W.hom)).hom ⟶ pullback z W.hom :=
        pullback.map z (U.ι ≫ W.hom) z W.hom (𝟙 _) U.ι (𝟙 _) (by simp) (by simp)
      have : IsOpenImmersion m :=
        inferInstanceAs (IsOpenImmersion (pullback.map z (U.ι ≫ W.hom) z W.hom (𝟙 _) U.ι (𝟙 _)
          (by simp) (by simp)))
      refine flat_of_comp_isOpenImmersion _ m ?_
      convert hflat using 1
      apply pullback.hom_ext
      · simp [m, pullback.map]
      · simp [m, pullback.map, ht₁]
    · intro S k p hp
      change p ≫ t₁ = _
      rw [← cancel_mono U.ι]
      simp only [Category.assoc]
      rw [ht₁, hform S k p hp, translation_transport]
      congr 5
      ext
      apply pullback.hom_ext <;> simp [-specGenericFibreInclusion_eq]

end Langlands.AbelianScheme.OmegaMinimalOpen
