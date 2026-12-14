import Langlands.Global.AdelicNormOneHeckePairing
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # Transport of canonical translations to the norm-one rational quotient -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.GroupScheme PositiveRealTorus AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "D" => intrinsicNormOneDecomposition F G hG
local notation "Γ" => canonicalRationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "e" => canonicalNormOneQuotientHomeomorph F G hG
local notation "μ" => canonicalMeasure F G
local notation "ν" => normOneRationalQuotientHaarMeasure F G

/-- The second coordinate of the canonical positive-centre product decomposition. -/
def canonicalNormOneProjection : A →* H where
  toFun g := ((D).symm g).2
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

local notation "pr" => canonicalNormOneProjection hG

@[simp] theorem canonicalNormOneProjection_coe (x : H) : pr x.val = x := by
  have he : D (1, x) = x.val := by rw [intrinsicNormOneDecomposition_apply, map_one, one_mul]
  change ((D).symm x.val).2 = x
  rw [← he, ContinuousMulEquiv.symm_apply_apply]

/-- The discarded factor belongs to the positive centre. -/
theorem exists_canonicalSubgroup_mul_projection (g : A) :
    ∃ a : canonicalSubgroup F G, g = a.val * (pr g).val := by
  obtain ⟨p, rfl⟩ := (D).surjective g
  refine ⟨positiveCentreEquiv F G hG p.1, ?_⟩
  change D p = _ * ((D).symm (D p)).2.val
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem canonicalNormOneQuotientHomeomorph_rightTranslate (g : A) (q : NormOneRationalQuotient F G) :
    e (LeftCosetSpace.rightTranslate Γ₁ (pr g) q) = LeftCosetSpace.rightTranslate Γ g (e q) := by
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ₁ q
  rw [LeftCosetSpace.rightTranslate_mk, coe_canonicalNormOneQuotientHomeomorph,
    normOneToQuotient_mk, normOneToQuotient_mk, LeftCosetSpace.rightTranslate_mk]
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG (x.val * g)
  have hmem : a.val ∈ Γ := subgroup_le_rationalSubgroup F G (canonicalRestrictionTorus F G)
    (canonicalRestrictionComponent F G) a.property
  rw [map_mul, canonicalNormOneProjection_coe] at ha
  rw [ha]
  exact (LeftCosetSpace.mk_subgroup_mul Γ ⟨_, hmem⟩ _).symm

/-- Pullback of canonical `L²` classes to the norm-one quotient. -/
def canonicalNormOnePullback : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG)

local notation "U" => canonicalNormOnePullback hG

theorem canonicalNormOnePullback_ae (x : Lp ℂ 2 μ) : U x =ᵐ[ν] x ∘ e :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_canonicalNormOneQuotientHomeomorph F G hG)

theorem canonicalNormOnePullback_rightAction (g : A) (x : Lp ℂ 2 μ) :
    U (canonicalL2RightAction F G centralSplitTorusCharacter hG g x) =
      normOneL2RightTranslate hG (pr g) (U x) := by
  let := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  have hp := measurePreserving_canonicalNormOneQuotientHomeomorph F G hG
  have hr := measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (pr g)
  apply Lp.ext
  refine (canonicalNormOnePullback_ae hG _).trans ?_
  refine (hp.quasiMeasurePreserving.ae_eq_comp (coeFn_rationalQuotientL2RightTranslate F G _
    (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) g x)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (normOneL2RightTranslate_ae hG _ _).symm
  refine Filter.EventuallyEq.trans ?_ (hr.quasiMeasurePreserving.ae_eq_comp
    (canonicalNormOnePullback_ae hG x)).symm
  filter_upwards with q
  simp only [Function.comp_apply, canonicalNormOneQuotientHomeomorph_rightTranslate]

/-- A finite inverse-translate eigenvector equation pulls back with the same
weights and scalar along any adelic group homomorphism. -/
theorem canonicalNormOnePullback_inverse_sum {L : Type*} [Group L] (emb : L →* A)
    {J : Type*} (s : Finset J) (w : J → ℂ) (u : J → L) (c : ℂ) (x : Lp ℂ 2 μ)
    (hx : ∑ i ∈ s, w i • canonicalL2RightAction F G centralSplitTorusCharacter hG (emb ((u i)⁻¹)) x =
      c • x) :
    ∑ i ∈ s, w i • normOneL2RightTranslate hG (pr (emb (u i)))⁻¹ (U x) = c • U x := by
  have he := congrArg U hx
  simp only [map_sum, map_smul, canonicalNormOnePullback_rightAction, map_inv] at he
  exact he

end Langlands.Global.RestrictionSplitCentre
