import Langlands.Ngo.Counting.TranslationModel

/-! # Equivariant copies in the geometric fibre of the translation model -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting.TranslationModel

open Langlands.GroupScheme

universe u

variable {k : Type u} [Field k] {X P : Over (Spec (.of k))}
  {U : Scheme.{u}} (d : U ⟶ Spec (.of k))
local notation "B" => Over.pullback d
local notation "A" => Over.mapPullbackAdj d

lemma finite_fst [IsFinite P.hom] : IsFinite (prod.fst : X ⨯ P ⟶ X).left :=
  MorphismProperty.of_isPullback (P := @IsFinite)
    (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd X P)).flip inferInstance

lemma etale_fst [Etale P.hom] : Etale (prod.fst : X ⨯ P ⟶ X).left :=
  MorphismProperty.of_isPullback (P := @Etale)
    (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd X P)).flip inferInstance

private lemma pullback_square {Y : Over (Spec (.of k))} (f : Y ⟶ X) :
    IsPullback (pullback.fst Y.hom d) ((B).map f).left f.left (pullback.fst X.hom d) := by
  have h : IsPullback (pullback.fst Y.hom d) (((B).map f).left ≫ pullback.snd X.hom d)
      (f.left ≫ X.hom) d := by
    rw [show ((B).map f).left ≫ pullback.snd X.hom d = pullback.snd Y.hom d from
      ((B).map f).w, f.w]
    exact IsPullback.of_hasPullback Y.hom d
  exact h.of_bot (by simp) (IsPullback.of_hasPullback X.hom d)

variable (X) (b : Over.mk d ⟶ P)

/-- The inclusion of the component at the chosen parameter. -/
def baseCopy : (B).obj X ⟶ (B).obj (X ⨯ P) :=
  (A).homEquiv _ _ (prod.lift (((A).homEquiv _ X).symm (𝟙 _)) (SchemeAction.parameter d _ ≫ b))

lemma baseCopy_fst : baseCopy X d b ≫ (B).map prod.fst = 𝟙 _ := by
  apply ((A).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, baseCopy, Equiv.symm_apply_apply, prod.lift_fst]

lemma baseCopy_clopen [IsFinite P.hom] [Etale P.hom] :
    IsOpenImmersion (baseCopy X d b).left ∧ IsClosedImmersion (baseCopy X d b).left := by
  let f := ((B).map (prod.fst : X ⨯ P ⟶ X)).left
  have : IsFinite f := MorphismProperty.of_isPullback (P := @IsFinite)
    (pullback_square d prod.fst) finite_fst
  have : Etale f := MorphismProperty.of_isPullback (P := @Etale)
    (pullback_square d prod.fst) etale_fst
  have : IsIso ((baseCopy X d b).left ≫ f) := by
    change IsIso (baseCopy X d b ≫ (B).map prod.fst).left
    rw [baseCopy_fst, Over.id_left]
    infer_instance
  exact ⟨FormallyUnramified.isOpenImmersion_of_comp f _, IsClosedImmersion.of_comp _ f⟩

variable {X}

lemma baseCopy_apply {Z : Over U} (x : Z ⟶ (B).obj X) :
    ((A).homEquiv _ _).symm (x ≫ baseCopy X d b) =
      prod.lift (((A).homEquiv _ _).symm x) (SchemeAction.parameter d _ ≫ b) := by
  have h : (Over.map d).map x ≫ SchemeAction.parameter d _ = SchemeAction.parameter d Z :=
    Over.OverMorphism.ext (Over.w x)
  rw [Adjunction.homEquiv_naturality_left_symm, baseCopy, Equiv.symm_apply_apply]
  apply prod.hom_ext
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst,
      ← Adjunction.homEquiv_naturality_left_symm, Category.comp_id]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, h]

variable [Finite k] [IsIso (overFrobenius P)] {G : GroupScheme (Spec (.of k))}
  (a : SchemeAction G X) (q : P ⟶ G.X)

lemma baseCopy_comm :
    baseCopy X d b ≫ (B).map ((shift a q).hom ≫ overFrobenius (X ⨯ P)) =
      (a.relativeTranslation d (b ≫ q) ≫ (B).map (overFrobenius X)) ≫ baseCopy X d b := by
  apply ((A).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, baseCopy_apply,
    Adjunction.homEquiv_naturality_right_symm, ← Category.id_comp (a.relativeTranslation _ _),
    a.relativeTranslation_apply, baseCopy, Equiv.symm_apply_apply]
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, ← comp_overFrobenius prod.fst,
      ← Category.assoc (shift a q).hom, shift_fst, ← Category.assoc, a.naturality,
      prod.lift_snd_assoc, prod.lift_fst, prod.lift_fst, Category.assoc]
  · rw [Category.assoc, Category.assoc, ← comp_overFrobenius prod.snd,
      ← Category.assoc (shift a q).hom, shift_snd, Category.assoc (prod.snd : X ⨯ P ⟶ P),
      IsIso.inv_hom_id, Category.comp_id, prod.lift_snd, prod.lift_snd]

/-- Transport the chosen inclusion by the inverse automorphism `n` times. -/
def copy (n : ℕ) : (B).obj X ⟶ (B).obj (X ⨯ P) :=
  baseCopy X d b ≫ (B).map ((shift a q).symm.pow n).hom

lemma copy_clopen [IsFinite P.hom] [Etale P.hom] (n : ℕ) :
    IsOpenImmersion (copy d b a q n).left ∧ IsClosedImmersion (copy d b a q n).left := by
  obtain ⟨ho,hc⟩ := baseCopy_clopen X d b
  rw [copy, Over.comp_left]
  constructor <;> infer_instance

lemma copy_comm (n : ℕ) :
    copy d b a q n ≫ (B).map ((shift a q).hom ≫ overFrobenius (X ⨯ P)) =
      (a.relativeTranslation d (b ≫ q) ≫ (B).map (overFrobenius X)) ≫ copy d b a q n := by
  let e := shift a q
  have h : (e.symm.pow n).hom ≫ (e.hom ≫ overFrobenius _) =
      (e.hom ≫ overFrobenius _) ≫ (e.symm.pow n).hom := by
    rw [Iso.pow_hom_eq_pow]
    apply frobeniusIterate_comp_of_comp (Φ := e.inv)
    rw [Iso.symm_hom, e.inv_hom_id_assoc, Category.assoc, ← comp_overFrobenius e.inv,
      e.hom_inv_id_assoc]
  rw [copy, Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    ← Category.assoc, baseCopy_comm, Category.assoc]

lemma copy_proj (n : ℕ) : ((shift a q).symm.pow n).hom ≫ prod.snd =
    prod.snd ≫ frobeniusIterate (overFrobenius P) n := by
  rw [Iso.pow_hom_eq_pow]
  exact frobeniusIterate_comp_of_comp (shift_inv_snd a q) n

variable {Z : Over U}

lemma copy_parameter (n : ℕ) (x : Z ⟶ (B).obj X) :
    ((A).homEquiv _ _).symm (x ≫ copy d b a q n) ≫ prod.snd =
      SchemeAction.parameter d Z ≫ b ≫ frobeniusIterate (overFrobenius P) n := by
  rw [copy, ← Category.assoc, Adjunction.homEquiv_naturality_right_symm,
    Category.assoc, copy_proj, baseCopy_apply, prod.lift_snd_assoc, Category.assoc]

lemma copy_surj (n : ℕ) (y : Z ⟶ (B).obj (X ⨯ P))
    (h : ((A).homEquiv _ _).symm y ≫ prod.snd =
      SchemeAction.parameter d Z ≫ b ≫ frobeniusIterate (overFrobenius P) n) :
    ∃ x, x ≫ copy d b a q n = y := by
  let e := (shift a q).symm.pow n
  let z := y ≫ (B).map e.inv
  have hz : z ≫ (B).map e.hom = y := by simp [z, ← Functor.map_comp]
  have hp : ((A).homEquiv _ _).symm z ≫ prod.snd = SchemeAction.parameter d Z ≫ b := by
    have hi (m : ℕ) : IsIso (frobeniusIterate (overFrobenius P) m) := by
      induction m with
      | zero => rw [frobeniusIterate_zero]; infer_instance
      | succ n ih => rw [frobeniusIterate_succ]; infer_instance
    have := hi n
    apply (cancel_mono (frobeniusIterate (overFrobenius P) n)).mp
    rw [Category.assoc, Category.assoc, ← copy_proj a q, ← Category.assoc,
      ← Adjunction.homEquiv_naturality_right_symm, hz, h]
  refine ⟨(A).homEquiv _ X (((A).homEquiv _ _).symm z ≫ prod.fst), ?_⟩
  rw [copy, ← Category.assoc, ← hz]
  apply congrArg (· ≫ (B).map e.hom)
  apply ((A).homEquiv _ _).symm.injective
  rw [baseCopy_apply, Equiv.symm_apply_apply, ← hp]
  apply prod.hom_ext <;> simp

lemma copies_bijective [IsIso (SchemeAction.parameter d Z)]
    (n : (Over.mk d ⟶ P) → ℕ)
    (hn : ∀ t, b ≫ frobeniusIterate (overFrobenius P) (n t) = t) :
    Function.Bijective fun tx : (Over.mk d ⟶ P) × (Z ⟶ (B).obj X) ↦
      tx.2 ≫ copy d b a q (n tx.1) := by
  constructor
  · rintro ⟨s,x⟩ ⟨t,y⟩ (h : x ≫ copy d b a q (n s) = y ≫ copy d b a q (n t))
    have h' := copy_parameter d b a q (n s) x
    rw [h, copy_parameter, hn, hn, cancel_epi] at h'
    subst t
    have : x ≫ baseCopy X d b = y ≫ baseCopy X d b := by
      rw [copy, ← Category.assoc, ← Category.assoc, cancel_mono] at h
      exact h
    have hxy := congrArg (· ≫ (B).map prod.fst) this
    rw [Category.assoc, Category.assoc, baseCopy_fst, Category.comp_id, Category.comp_id] at hxy
    exact Prod.ext rfl hxy
  · intro y
    let t := inv (SchemeAction.parameter d Z) ≫ ((A).homEquiv _ _).symm y ≫ prod.snd
    obtain ⟨x,hx⟩ := copy_surj d b a q (n t) y (by rw [hn]; simp [t])
    exact ⟨(t,x), hx⟩

end Langlands.Ngo.Counting.TranslationModel
