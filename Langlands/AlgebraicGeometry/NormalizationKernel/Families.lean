import Langlands.AlgebraicGeometry.NormalizationKernel.Transport
import Langlands.AlgebraicGeometry.Picard.RigidifiedClassesZariskiGluingProof
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Testing framed families on affine schemes -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.NormalizationKernel
open NormalizationUnits Picard

section Square
variable {Y Z Y' Z' : Scheme.{u}} {ξ : Z ⟶ Y} {ξ' : Z' ⟶ Y'}
  {L M : RigidifiedLineBundle ξ} {a : Y' ⟶ Y} {b : Z' ⟶ Z} (h : ξ' ≫ a = b ≫ ξ)

lemma pull_tensor (inj : ∀ W, Function.Injective (ξ'.app W)) (L M : RigidifiedLineBundle ξ) :
    let F := RigidifiedLineBundle.pullback a b h
    Nonempty (F.obj (tensor L M) ≅ tensor (F.obj L) (F.obj M)) := by
  intro F
  obtain ⟨s, hs⟩ := matches_exists (F.obj (tensor L M))
  obtain ⟨t, ht⟩ := matches_exists (tensor (F.obj L) (F.obj M))
  suffices s = t by rw [← this] at ht; exact matches_iso inj hs ht
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ξ').property ?_
  intro x _
  obtain ⟨U, hu, v, hv⟩ := rep_local L (a x)
  obtain ⟨V, hw, w, hw'⟩ := rep_local M (a x)
  let W := U ⊓ V
  have hv' := hv.shrink (show W ≤ U from inf_le_left)
  have hw'' := hw'.shrink (show W ≤ V from inf_le_right)
  have l := le_refl (a ⁻¹ᵁ W)
  have k := square_le l h
  refine ⟨a ⁻¹ᵁ W, le_top, ⟨hu, hw⟩, (hs _ _ (pull_rep h l k (hv'.mul hw''))).symm.trans ?_⟩
  rw [map_mul]
  exact ht _ _ ((pull_rep h l k hv').mul (pull_rep h l k hw''))

lemma reflect_class [IsOpenImmersion a] [IsOpenImmersion b]
    (inj : ∀ W, Function.Injective (ξ'.app W)) {U : Y.Opens}
    (ha : U ≤ a.opensRange) (hb : ξ ⁻¹ᵁ U ≤ b.opensRange)
    {v w : Γ(Z, ξ ⁻¹ᵁ U)ˣ} (hv : Represents L (U := U) v) (hw : Represents M (U := U) w)
    (e : (RigidifiedLineBundle.pullback a b h).obj L ≅ (RigidifiedLineBundle.pullback a b h).obj M) :
    proj ξ v = proj ξ w := by
  have l := le_refl (a ⁻¹ᵁ U)
  have k := square_le l h
  let ρ := Units.map (b.appLE _ _ k).hom.toMonoidHom
  have he : proj ξ' (U := a ⁻¹ᵁ U) (ρ v) = proj ξ' (ρ w) :=
    ((pull_rep h l k hv).map e).eq (pull_rep h l k hw)
  obtain ⟨r, hr⟩ := lift_ratio ξ' inj he
  have := a.isIso_app U ha
  let u := Units.map (inv (a.app U)).hom.toMonoidHom r
  have hu : a.appLE _ _ l u.val = r.val := by
    rw [Scheme.Hom.appLE_eq_app]
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (a.app U)) r.val
  have eq : ρ (up ξ u) = ρ (v * w⁻¹) := by
    rw [map_mul, map_inv, ← hr]
    exact Units.ext ((square_app l k u.val h).trans (congrArg (ξ'.app _) hu))
  have hU : ξ' ⁻¹ᵁ (a ⁻¹ᵁ U) = b ⁻¹ᵁ (ξ ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, h]; rfl
  have := b.isIso_app _ hb
  have : IsIso (homOfLE k) := by rw [show homOfLE k = eqToHom hU from Subsingleton.elim _ _]; infer_instance
  have : IsIso (b.appLE _ _ k) := by unfold Scheme.Hom.appLE; infer_instance
  have hh : up ξ u = v * w⁻¹ := Units.ext
    ((ConcreteCategory.bijective_of_isIso (b.appLE _ _ k)).1 (congrArg Units.val eq))
  have hvw : v = up ξ u * w := by rw [hh, inv_mul_cancel_right]
  rw [hvw, proj_mul, proj_up, zero_add]

end Square

variable {B Y Z : Scheme.{u}} (y : Y ⟶ B) (ξ : Z ⟶ Y) {T P R : Over B}

lemma value_square (p : T ⟶ P) : normalizationBaseChange y ξ T.hom ≫ change y p =
    change (ξ ≫ y) p ≫ normalizationBaseChange y ξ P.hom := by
  apply pullback.hom_ext <;> simp [change, normalizationBaseChange]

lemma change_comp (p : T ⟶ P) (q : P ⟶ R) : change y p ≫ change y q = change y (p ≫ q) := by
  apply pullback.hom_ext <;> simp [change]

def value_comp (L : RigidifiedLineBundle (normalizationBaseChange y ξ R.hom))
    (p : T ⟶ P) (q : P ⟶ R) : value y ξ (value y ξ L q) p ≅ value y ξ L (p ≫ q) :=
  (RigidifiedLineBundle.pullbackCompTo _ _ _ _ _ _ (change_comp y p q) (change_comp (ξ ≫ y) p q)
    (value_square y ξ q) (value_square y ξ p) (value_square y ξ (p ≫ q))).app L

def value_iso {L M : RigidifiedLineBundle (normalizationBaseChange y ξ P.hom)}
    (e : L ≅ M) (p : T ⟶ P) : value y ξ L p ≅ value y ξ M p :=
  (RigidifiedLineBundle.pullback _ _ (value_square y ξ p)).mapIso e

lemma change_range (p : T ⟶ P) [IsOpenImmersion p.left] :
    letI : IsOpenImmersion (change y p) := by unfold change; infer_instance
    pullback.snd y P.hom ⁻¹ᵁ p.left.opensRange ≤ (change y p).opensRange := by
  have hp : IsPullback (change y p) (pullback.snd y T.hom) (pullback.snd y P.hom) p.left := by
    refine IsPullback.of_right ?_ (by simp [change]) (IsPullback.of_hasPullback y P.hom)
    simpa [change] using (IsPullback.of_hasPullback y T.hom)
  rintro x ⟨t, ht⟩
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hp x t ht.symm
  exact ⟨z, hz⟩

theorem iso_of_tests (inj : ∀ (T : Over B) W, Function.Injective
    ((normalizationBaseChange y ξ T.hom).app W))
    {L M : RigidifiedLineBundle (normalizationBaseChange y ξ P.hom)}
    (e : ∀ (T : Over B) [IsAffine T.left] (p : T ⟶ P), Nonempty (value y ξ L p ≅ value y ξ M p)) :
    Nonempty (L ≅ M) := by
  let ν := normalizationBaseChange y ξ P.hom
  obtain ⟨s, hs⟩ := matches_exists L
  obtain ⟨t, ht⟩ := matches_exists M
  suffices s = t by rw [← this] at ht; exact matches_iso (inj P) hs ht
  refine TopCat.Presheaf.IsSheaf.section_ext (Q ν).property ?_
  intro x _
  let r := pullback.snd y P.hom
  obtain ⟨D, hD, hxD, -⟩ := exists_isAffineOpen_mem_and_subset (show r x ∈ ⊤ from trivial)
  let T := Over.mk (D.ι ≫ P.hom)
  let p : T ⟶ P := Over.homMk D.ι rfl
  have : IsAffine T.left := hD
  have : IsOpenImmersion p.left := inferInstanceAs (IsOpenImmersion D.ι)
  have : IsOpenImmersion (change y p) := by unfold change; infer_instance
  have : IsOpenImmersion (change (ξ ≫ y) p) := by unfold change; infer_instance
  obtain ⟨U, hx, v, hv⟩ := rep_local L x
  obtain ⟨V, hx', w, hw⟩ := rep_local M x
  let W := U ⊓ V ⊓ r ⁻¹ᵁ p.left.opensRange
  have hD' : r x ∈ p.left.opensRange := ⟨⟨r x, hxD⟩, rfl⟩
  have ha : W ≤ (change y p).opensRange := inf_le_right.trans (change_range y p)
  have hb : ν ⁻¹ᵁ W ≤ (change (ξ ≫ y) p).opensRange := by
    refine (ν.preimage_mono inf_le_right).trans ?_
    have hr : ν ≫ r = pullback.snd (ξ ≫ y) P.hom := by simp [ν, r, normalizationBaseChange]
    rw [← Scheme.Hom.comp_preimage, hr]
    exact change_range (ξ ≫ y) p
  have hv' := hv.shrink (show W ≤ U from inf_le_left.trans inf_le_left)
  have hw' := hw.shrink (show W ≤ V from inf_le_left.trans inf_le_right)
  exact ⟨W, le_top, ⟨⟨hx, hx'⟩, hD'⟩, (hs _ _ hv').symm.trans
    ((reflect_class (value_square y ξ p) (inj T) ha hb hv' hw' (e T p).some).trans (ht _ _ hw'))⟩

end Langlands.AlgebraicGeometry.NormalizationKernel
