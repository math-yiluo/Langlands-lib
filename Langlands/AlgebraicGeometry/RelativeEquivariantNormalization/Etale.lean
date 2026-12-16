import Langlands.AlgebraicGeometry.NormalizationModuli
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.GenericPoints
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Finite étale pullback of simultaneous normalizations -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry

variable {Y Y' Z Z' S : Scheme.{u}}

/-- An open dense in each fibre of a finite type map contains all generic points,
even if the base has infinitely many irreducible components. -/
theorem mem_of_generic_of_dense_fibers (y : Y ⟶ S) [LocallyOfFiniteType y] [QuasiCompact y]
    (U : Y.Opens) (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y)))
    (p : Y) (hp : p ∈ genericPoints Y) : p ∈ U := by
  let s := y p
  have : AlgebraicGeometry.IsNoetherian (y.fiber s) := by
    unfold Scheme.Hom.fiber
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨inferInstance, inferInstance⟩
  have hg : y.asFiber p ∈ genericPoints (y.fiber s) :=
    mem_genericPoints_of_mem_genericPoints_image (y.fiberι s) (y.fiberι s).continuous
      (y.fiberι s).isEmbedding.injective (by simpa [s])
  obtain ⟨V, ho, hn, hV⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (closure {y.asFiber p}) hg
  obtain ⟨v, hv, hv'⟩ := (hd s).exists_mem_open ho hn
  have hsp : y.asFiber p ⤳ v := specializes_iff_mem_closure.mpr (hV hv')
  have := (hsp.map (y.fiberι s).continuous).mem_open U.isOpen hv
  simpa [s] using this

/-- Pulling a fibrewise dense open back along an open morphism after every base change. -/
theorem dense_fibers_preimage (y : Y ⟶ S) (e : Y' ⟶ Y) [UniversallyOpen e]
    (U : Y.Opens) (hd : ∀ s : S, Dense (y.fiberι s ⁻¹' (U : Set Y))) (s : S) :
    Dense ((e ≫ y).fiberι s ⁻¹' (e ⁻¹ᵁ U : Set Y')) := by
  let h := IsPullback.of_hasPullback y (S.fromSpecResidueField s)
  let k := IsPullback.of_hasPullback (e ≫ y) (S.fromSpecResidueField s)
  have sq := k.of_bot' h
  let d := h.lift (pullback.fst _ _ ≫ e) (pullback.snd (e ≫ y) (S.fromSpecResidueField s))
    (by rw [Category.assoc, pullback.condition])
  have : UniversallyOpen d := MorphismProperty.of_isPullback sq (inferInstance : UniversallyOpen e)
  refine ((hd s).preimage d.isOpenMap).mono ?_
  intro p hp
  change e (pullback.fst (e ≫ y) (S.fromSpecResidueField s) p) ∈ U
  rw [← Scheme.Hom.comp_apply, congrArg (fun f => f p) sq.w]
  exact hp

/-- Pulling back the normalization map along a finite étale map to the family
preserves simultaneous normalization over the same parameter scheme. -/
theorem IsSimultaneousNormalization.of_finite_etale
    {y : Y ⟶ S} [LocallyOfFiniteType y] [QuasiCompact y] {ξ : Z ⟶ Y}
    (h : IsSimultaneousNormalization y ξ) {e : Y' ⟶ Y} [IsFinite e] [Etale e]
    {f : Z' ⟶ Z} {ξ' : Z' ⟶ Y'} (sq : IsPullback ξ' f e ξ) :
    IsSimultaneousNormalization (e ≫ y) ξ' := by
  obtain ⟨hpr, hb, hp, hs, U, hi, hd⟩ := h
  have : IsFinite f := MorphismProperty.of_isPullback sq (inferInstance : IsFinite e)
  have : Etale f := MorphismProperty.of_isPullback sq (inferInstance : Etale e)
  have hU : IsIso (ξ' ∣_ e ⁻¹ᵁ U) := by
    have t := (isPullback_morphismRestrict ξ' (e ⁻¹ᵁ U)).paste_vert sq
    rw [← morphismRestrict_ι] at t
    exact (t.of_bot' (isPullback_morphismRestrict ξ U)).isIso_fst_of_isIso
  refine ⟨MorphismProperty.of_isPullback sq.flip hpr, ?_, ?_, ?_,
    e ⁻¹ᵁ U, hU, dense_fibers_preimage y e U hd⟩
  · apply isBirational_of_isIso_morphismRestrict ξ' _ hU
    · intro p hgen
      change e (ξ' p) ∈ U
      rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
      exact mem_of_generic_of_dense_fibers y U hd _ (hb.bijOn.mapsTo (f.mem_genericPoints_of_flat hgen))
    · exact fun p hgen => mem_of_generic_of_dense_fibers y U hd _ (e.mem_genericPoints_of_flat hgen)
  · rw [← Category.assoc, sq.w, Category.assoc]
    infer_instance
  · rw [← Category.assoc, sq.w, Category.assoc]
    infer_instance

namespace NormalizationFamily

variable {A : Scheme.{u}} {y : Y ⟶ A} {a : S ⟶ A} (M : NormalizationFamily y a)

@[reassoc]
theorem toFamily_parameter : M.toFamily ≫ y = M.proj ≫ a := by
  simp only [toFamily, proj, Category.assoc, pullback.condition]

variable [LocallyOfFiniteType y] [QuasiCompact y] {y' : Y' ⟶ A} {e : Y' ⟶ Y}
    [IsFinite e] [Etale e] {f : Z' ⟶ M.Z} {g : Z' ⟶ Y'}

/-- A cartesian lift to a finite étale cover of the target gives a new family. -/
noncomputable def etaleLift (he : e ≫ y = y') (sq : IsPullback g f e M.toFamily) :
    NormalizationFamily y' a where
  Z := Z'
  ξ := pullback.lift g (f ≫ M.proj) (by rw [← he, ← Category.assoc, sq.w, Category.assoc,
    toFamily_parameter, Category.assoc])
  normalization := by
    subst y'
    let t := IsPullback.of_hasPullback y a
    let u := IsPullback.of_hasPullback (e ≫ y) a
    let d := t.lift (pullback.fst (e ≫ y) a ≫ e) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
    have td : IsPullback (pullback.fst (e ≫ y) a) d e (pullback.fst y a) := u.of_bot' t
    have : IsFinite d := MorphismProperty.of_isPullback td (inferInstance : IsFinite e)
    have : Etale d := MorphismProperty.of_isPullback td (inferInstance : Etale e)
    have hd : d ≫ pullback.snd y a = pullback.snd (e ≫ y) a := t.lift_snd ..
    rw [← hd]
    apply M.normalization.of_finite_etale (f := f)
    refine .of_right ?_ ?_ td
    · rw [pullback.lift_fst]
      exact sq
    · apply pullback.hom_ext
      · rw [Category.assoc, ← td.w, pullback.lift_fst_assoc, sq.w, Category.assoc]
        rfl
      · rw [Category.assoc, hd, pullback.lift_snd, Category.assoc]
        rfl

@[simp] theorem etaleLift_toFamily (he : e ≫ y = y') (sq : IsPullback g f e M.toFamily) :
    (M.etaleLift he sq).toFamily = g := pullback.lift_fst ..

@[simp] theorem etaleLift_proj (he : e ≫ y = y') (sq : IsPullback g f e M.toFamily) :
    (M.etaleLift he sq).proj = f ≫ M.proj := pullback.lift_snd ..

end NormalizationFamily

/-- Finite étale surjections of the source preserve the cover hypotheses. -/
theorem IsGenericallyEtaleCurveCover.of_finite_etale {A X : Scheme.{u}}
    {q : Y ⟶ X} {x : X ⟶ A} (h : IsGenericallyEtaleCurveCover q x)
    (e : Y' ⟶ Y) [IsFinite e] [Etale e] [Surjective e] :
    IsGenericallyEtaleCurveCover (e ≫ q) x := by
  obtain ⟨hp, hs, hg, hfin, hf, hsur, U, he, hd⟩ := h
  refine ⟨hp, hs, hg, inferInstance, inferInstance, inferInstance, U, ?_, hd⟩
  rw [morphismRestrict_comp]
  have hee : Etale (e ∣_ q ⁻¹ᵁ U) := MorphismProperty.of_isPullback
    (isPullback_morphismRestrict e _).flip (inferInstance : Etale e)
  exact @Etale.etale_comp _ _ _ _ _ hee he

end Langlands.AlgebraicGeometry
