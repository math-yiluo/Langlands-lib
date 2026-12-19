import Langlands.Endoscopy.Weighted.FixedCenterCharacters
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Comparison of integral coroot images in the fixed centre -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Submodule

namespace FixedCenterCharacters

variable {A B E : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ) (s : Γ →* E.datum.Aut)

/-- The equality of the sets of Levi coroot lines gives equality of their spans. -/
private theorem leviSpan :
    (span ℚ (A.coroots M.first)).map ψ.push.toLinearMap = span ℚ (B.coroots M.second) := by
  have h : (fun x => ℚ ∙ x) '' (ψ.push '' A.coroots M.first) =
      (fun y => ℚ ∙ y) '' B.coroots M.second := by
    rw [Set.image_image]
    exact M.coroots
  have he := congrArg sSup h
  rw [sSup_image, sSup_image, ← span_eq_iSup_of_singleton_spans,
    ← span_eq_iSup_of_singleton_spans] at he
  rw [map_span]
  exact he

private theorem mapLevi (a : A.Y →+ E.Y)
    (ha : a '' (A.datum.coroot '' M.first) = Set.range E.datum.coroot) :
    (span ℚ (B.coroots M.second)).map
        ((a.toIntLinearMap.baseChange ℚ).comp ψ.push.symm.toLinearMap) =
      span ℚ (E.coroots Set.univ) := by
  have him : a.toIntLinearMap.baseChange ℚ '' A.coroots M.first = E.coroots Set.univ := by
    rw [BasedDatum.coroots, Set.image_image, BasedDatum.coroots, Set.image_univ,
      Set.range_comp, ← ha, Set.image_image, Set.image_image]
    rfl
  rw [← leviSpan M, ← Submodule.map_comp, LinearMap.comp_assoc, LinearEquiv.symm_comp,
    LinearMap.comp_id, map_span, him]

private theorem equivariant (a : A.Y →+ E.Y)
    (ha : ∀ γ y, a ((ρ.first γ).coweightEquiv.symm y) = (s γ).coweightEquiv.symm (a y))
    (g : Γ) (y : B.YQ) :
    a.toIntLinearMap.baseChange ℚ (ψ.push.symm
      ((ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _ y)) =
    (s g).coweightEquiv.symm.baseChange ℤ ℚ _ _ (a.toIntLinearMap.baseChange ℚ (ψ.push.symm y)) := by
  obtain ⟨x, rfl⟩ := ψ.push.surjective y
  rw [(ρ.compat g).2.2.2, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have he : a.toIntLinearMap.comp (ρ.first g).coweightEquiv.symm.toLinearMap =
      (s g).coweightEquiv.symm.toLinearMap.comp a.toIntLinearMap := LinearMap.ext (ha g)
  have he' := congrArg (LinearMap.baseChange ℚ) he
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at he'
  exact DFunLike.congr_fun he' x

/-- Averaging an extension of the quotient map makes it invariant without
changing its values on the embedded space. -/
private theorem invariantExtension {V W U : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup U] [Module ℚ U] (f : V →ₗ[ℚ] W) (hf : Function.Injective f)
    (σ : Γ → W ≃ₗ[ℚ] W) (hm : ∀ g h x, σ (g * h) x = σ g (σ h x))
    (p : V →ₗ[ℚ] U) (hp : ∀ g x, ∃ y, σ g (f x) = f y ∧ p y = p x) :
    ∃ F : W →ₗ[ℚ] U, (∀ g x, F (σ g x) = F x) ∧ ∀ x, F (f x) = p x := by
  let := Fintype.ofFinite Γ
  let t := p.comp f.leftInverse
  have ht (g : Γ) (x : V) : t (σ g (f x)) = p x := by
    obtain ⟨y, hy, he⟩ := hp g x
    change p (f.leftInverse (σ g (f x))) = p x
    rw [hy, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf), he]
  let T := ∑ g, t.comp (σ g).toLinearMap
  have hT (x : W) : T x = ∑ g, t (σ g x) := by simp [T, LinearMap.sum_apply]
  refine ⟨(Fintype.card Γ : ℚ)⁻¹ • T, ?_, ?_⟩
  · intro g x
    simp only [LinearMap.smul_apply, hT, ← hm]
    exact congrArg ((Fintype.card Γ : ℚ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulRight g) fun h => t (σ h x))
  · intro x
    have hn : (Fintype.card Γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [LinearMap.smul_apply, hT, ht, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Both maps on rational quotients, specified on representatives from the second space. -/
private theorem quotientMaps (f : B.YQ →ₗ[ℚ] E.YQ) (hf : Function.Injective f)
    (he : ∀ g y, f ((ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _ y) =
      (s g).coweightEquiv.symm.baseChange ℤ ℚ _ _ (f y))
    (hl : (span ℚ (B.coroots M.second)).map f = span ℚ (E.coroots Set.univ)) :
    ∃ (q : (E.YQ ⧸ relations E s) →ₗ[ℚ] (B.YQ ⧸ M.relations))
      (i : (B.YQ ⧸ M.relations) →ₗ[ℚ] (E.YQ ⧸ relations E s)),
      (∀ y, q ((relations E s).mkQ (f y)) = M.relations.mkQ y) ∧
      (∀ y, i (M.relations.mkQ y) = (relations E s).mkQ (f y)) := by
  let σ := fun g => (s g).coweightEquiv.symm.baseChange ℤ ℚ _ _
  have hm (g h : Γ) (x : E.YQ) : σ (g * h) x = σ g (σ h x) := by
    unfold σ
    rw [map_mul, RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
      LinearEquiv.trans_symm, LinearEquiv.baseChange_trans]
    rfl
  have hp (g : Γ) (x : B.YQ) : ∃ y, σ g (f x) = f y ∧ M.relations.mkQ y = M.relations.mkQ x := by
    refine ⟨_, (he g x).symm, Eq.symm ?_⟩
    apply (Submodule.Quotient.eq M.relations).mpr
    exact mem_sup_left (subset_span ⟨g, x, rfl⟩)
  obtain ⟨F, hfix, hF⟩ := invariantExtension f hf σ hm M.relations.mkQ hp
  have hker : relations E s ≤ LinearMap.ker F := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨g, y, rfl⟩
      change F (y - σ g y) = 0
      rw [map_sub, hfix, sub_self]
    · rw [← hl]
      rintro _ ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker, hF]
      exact (Submodule.Quotient.mk_eq_zero M.relations).mpr (mem_sup_right hy)
  have hmap : M.relations ≤ (relations E s).comap f := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨g, y, rfl⟩
      apply mem_comap.mpr
      rw [map_sub, he]
      exact mem_sup_left (subset_span ⟨g, f y, rfl⟩)
    · rw [← map_le_iff_le_comap, hl]
      exact le_sup_right
  exact ⟨(relations E s).liftQ F hker, M.relations.mapQ (relations E s) f hmap,
    hF, fun _ => rfl⟩

end FixedCenterCharacters

open FixedCenterCharacters

-- Match the universe order of `CorootCharacterImagesStatement`.
/-- The two integral coroot images embed together in the relative coinvariants,
with the first lattice transported by the rational isogeny. -/
theorem corootCharacterImages.{u, yE, iA, xA, yA, iB, xB, yB, iE, xE}
    {A : BasedDatum.{iA, xA, yA}} {B : BasedDatum.{iB, xB, yB}} {ψ : Isogeny A B}
    {Γ : Type u} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (E : BasedDatum.{iE, xE, yE}) (s : Γ →* E.datum.Aut) :
    CorootCharacterImagesStatement M E s := by
  intro a b ha he hl hb S₁ S₂
  let f := (a.toIntLinearMap.baseChange ℚ).comp ψ.push.symm.toLinearMap
  have hf : Function.Injective f := by
    let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
    exact (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) a.toIntLinearMap ha).comp
      ψ.push.symm.injective
  obtain ⟨q, i, hq, hi⟩ := quotientMaps M s f hf (equivariant s a he) (mapLevi M a hl)
  let u := q.toAddMonoidHom.comp (X E s).subtype.toAddMonoidHom
  have h₁ (x : A.Y) : (restrict E s (a x)).val =
      (relations E s).mkQ (f (ψ.push (ratMap A.Y x))) :=
    congrArg (relations E s).mkQ (congrArg (a.toIntLinearMap.baseChange ℚ)
      (ψ.push.symm_apply_apply (ratMap A.Y x)).symm)
  have h₂ (y : B.Y) : (restrict E s (b y)).val = (relations E s).mkQ (f (ratMap B.Y y)) :=
    congrArg (relations E s).mkQ (hb y).symm
  have hu (z : ↥(S₁ ⊔ S₂)) : i (u z.val) = z.val.val := by
    obtain ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, hz⟩ := AddSubgroup.mem_sup.mp z.property
    rw [← hz]
    change i (q ((restrict E s (a x)).val + (restrict E s (b y)).val)) =
      (restrict E s (a x)).val + (restrict E s (b y)).val
    rw [h₁, h₂, map_add, hq, hq, map_add, hi, hi]
  refine ⟨u.comp (S₁ ⊔ S₂).subtype, ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext ((hu x).symm.trans ((congrArg i h).trans (hu y))))
  · rw [← AddSubgroup.map_map, AddSubgroup.map_addSubgroupOf_eq_of_le le_sup_left]
    unfold S₁ image LeviPair.S₁
    rw [AddSubgroup.map_map]
    congr 1
    apply AddMonoidHom.ext
    intro x
    change q (restrict E s (a x)).val = M.relations.mkQ (ψ.push (ratMap A.Y x))
    rw [h₁, hq]
  · rw [← AddSubgroup.map_map, AddSubgroup.map_addSubgroupOf_eq_of_le le_sup_right]
    unfold S₂ image LeviPair.S₂
    rw [AddSubgroup.map_map]
    congr 1
    apply AddMonoidHom.ext
    intro y
    change q (restrict E s (b y)).val = M.relations.mkQ (ratMap B.Y y)
    rw [h₂, hq]

end Langlands.Endoscopy.Weighted
