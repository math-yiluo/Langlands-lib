import Langlands.Representation.RealReductive.IdentityComponentInduction
import Langlands.Representation.RealReductive.IdentityComponentCompactConjugation
import Langlands.Representation.RealReductive.InductionOrthogonalSum

/-! # Compact Levi actions in the identity component model -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Function
namespace Langlands.RealReductive
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 1200000
local notation "K" => R.maximalCompact
local notation "K₀" => R.identityComponent.maximalCompact
local notation "μ₀" => R.identityComponent.maximalCompactHaar
local notation "ι₀" => R.identityCompactInclusion

/-- The compact conjugation automorphism preserves normalized Haar measure
on the compact subgroup of the identity component. -/
theorem RealReductiveGroup.measurePreserving_identityComponentCompactConj (k : K) :
    MeasurePreserving (R.identityComponentCompactConj k) μ₀ μ₀ := by
  let e := R.identityComponentCompactConj k
  have he : Continuous e := by
    exact (((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).subtype_mk _).subtype_mk _
  let : IsHaarMeasure ((μ₀).map e) :=
    isHaarMeasure_map_of_isFiniteMeasure μ₀ e.toMonoidHom he e.surjective
  let : IsProbabilityMeasure ((μ₀).map e) :=
    (Measure.isProbabilityMeasure_map_iff he.measurable.aemeasurable).mpr inferInstance
  exact ⟨he.measurable, isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

namespace ParabolicPair
variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (hI : R.IsInnerType) (hu : σ.IsUnitary)
local notation "Q" => P.componentPair
local notation "τ" => P.componentCoefficient σ
local notation "e₀" => P.componentInductionEquiv σ ν hI hu
local notation "π" => P.normalizedInduction σ ν
local notation "L" => Lp σ.Space 2 μ₀

/-- The compact picture on the identity component, viewed in its ambient
Hilbert space of square integrable functions. -/
def componentCompactModel : (π).Space →L[ℂ] L :=
  ((Q).normalizedInductionSpace τ ν).subtypeL.comp (e₀).toContinuousLinearEquiv.toContinuousLinearMap

local notation "E" => P.componentCompactModel σ ν hI hu

theorem componentCompactModel_injective : Injective E :=
  fun _ _ h => (e₀).injective (Subtype.ext h)

private theorem ae_componentCompactModel_vector {f : C(K, σ.Space)} (hf : P.IsCompactCovariant σ f) :
    E (P.compactPictureVector ν hf) =ᵐ[μ₀] fun k => f (ι₀ k) := by
  change ((e₀ (P.compactPictureVector ν hf)).val : L) =ᵐ[μ₀] _
  rw [P.componentInductionEquiv_compactPictureVector]
  exact coeFn_compactPictureVector (P.isCompactCovariant_componentCompactRestriction σ hf)

private theorem componentCompactRestriction_translate (m : P.compactLevi)
    {f : C(K, σ.Space)} (hf : P.IsCompactCovariant σ f) (k : K₀) :
    P.compactTranslate ν ((m : K) : G) hf (ι₀ k) =
      σ.action (P.compactLeviToZeroLevi m) (f (ι₀ (R.identityComponentCompactConj (m : K)⁻¹ k))) := by
  let a := ι₀ (R.identityComponentCompactConj (m : K)⁻¹ k)
  have ha : (m : K)⁻¹ * ι₀ k = a * (m : K)⁻¹ := by
    have h : a = (m : K)⁻¹ * ι₀ k * ((m : K)⁻¹)⁻¹ := rfl
    rw [h, inv_mul_cancel_right]
  rw [compactTranslate_apply_compact,ha]
  have h := hf a _ ((m : K)⁻¹).property ((m⁻¹ : P.compactLevi).property)
  change f (a * (m : K)⁻¹) = σ.action (P.compactLeviToZeroLevi m)⁻¹⁻¹ (f a) at h
  rw [inv_inv] at h
  exact h

/-- A compact Levi element acts by its coefficient action together with
precomposition by inverse conjugation on the compact variable. -/
theorem ae_componentCompactModel_compactLevi (m : P.compactLevi) (x : (π).Space) :
    E ((π).action ((m : K) : G) x) =ᵐ[μ₀] fun k =>
      σ.action (P.compactLeviToZeroLevi m) (E x (R.identityComponentCompactConj (m : K)⁻¹ k)) := by
  let a := R.identityComponentCompactConj (m : K)⁻¹
  have ha := RealReductiveGroup.measurePreserving_identityComponentCompactConj (R := R) (m : K)⁻¹
  let B := σ.action (P.compactLeviToZeroLevi m)
  let T := (Lp.compMeasurePreservingₗᵢ («E» := σ.Space) (p := 2) ℂ a ha).toContinuousLinearMap
  let F := (B.compLpL 2 μ₀).comp T
  have hF (z : L) : F z =ᵐ[μ₀] fun k => B (z (a k)) := by
    refine (B.coeFn_compLpL (T z)).trans ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving z ha] with k hk
    exact congrArg B hk
  have eq : (E).comp ((π).action ((m : K) : G)) = F.comp E := by
    apply ContinuousLinearMap.ext
    apply congrFun
    apply ext_compactPictureVector (P := P) (σ := σ) (ν := ν)
      ((E).comp ((π).action ((m : K) : G))).continuous (F.comp E).continuous
    intro f hf
    change E (P.normalizedInductionRep σ ν ((m : K) : G) (P.compactPictureVector ν hf)) =
      F (E (P.compactPictureVector ν hf))
    rw [normalizedInductionRep_compactPictureVector]
    apply Lp.ext
    refine (P.ae_componentCompactModel_vector σ ν hI hu _).trans (Filter.EventuallyEq.trans ?_ (hF _).symm)
    filter_upwards [ha.quasiMeasurePreserving.ae (P.ae_componentCompactModel_vector σ ν hI hu hf)] with k hk
    exact (P.componentCompactRestriction_translate σ ν m hf k).trans (congrArg B hk.symm)
  rw [← ContinuousLinearMap.comp_apply,eq]
  exact hF _

/-- Conjugating an operator acting pointwise on the component model by
a compact Levi element just conjugates its action on the coefficient. -/
theorem ae_componentCompactModel_conjugate (m : P.compactLevi)
    (F : (π).Space → (π).Space) (B : σ.Space →L[ℂ] σ.Space)
    (hF : ∀ y, E (F y) =ᵐ[μ₀] fun k => B (E y k)) (x : (π).Space) :
    E ((π).action ((m : K) : G) (F ((π).action ((m : K) : G)⁻¹ x))) =ᵐ[μ₀] fun k =>
      σ.action (P.compactLeviToZeroLevi m) (B (σ.action (P.compactLeviToZeroLevi m)⁻¹ (E x k))) := by
  let y := (π).action ((m : K) : G)⁻¹ x
  have h := P.ae_componentCompactModel_compactLevi σ ν hI hu m y
  rw [show (π).action ((m : K) : G) y = x by
    dsimp only [y]
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,
      one_apply_eq_self]] at h
  have ha := RealReductiveGroup.measurePreserving_identityComponentCompactConj (R := R) (m : K)⁻¹
  filter_upwards [P.ae_componentCompactModel_compactLevi σ ν hI hu m (F y),
    ha.quasiMeasurePreserving.ae (hF y),h] with k h₁ h₂ h₃
  exact h₁.trans (congrArg (σ.action (P.compactLeviToZeroLevi m)) (h₂.trans (by
    apply congrArg B
    rw [h₃,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,
      one_apply_eq_self])))

/-- A central compact Levi element acting by a scalar on the values of a
vector acts by that scalar on the vector itself. -/
theorem action_eq_smul_of_compactModel (m : P.compactLevi) (hc : ((m : K) : G) ∈ Subgroup.center G)
    (x : (π).Space) (b : ℂ)
    (hx : ∀ᵐ k ∂μ₀, σ.action (P.compactLeviToZeroLevi m) (E x k) = b • E x k) :
    (π).action ((m : K) : G) x = b • x := by
  apply P.componentCompactModel_injective σ ν hI hu
  rw [map_smul]
  apply Lp.ext
  refine (P.ae_componentCompactModel_compactLevi σ ν hI hu m x).trans ?_
  filter_upwards [hx,Lp.coeFn_smul b (E x)] with k hk hk'
  have he : R.identityComponentCompactConj (m : K)⁻¹ k = k := by
    apply Subtype.ext
    apply Subtype.ext
    change ((m : K) : G)⁻¹ * (ι₀ k : G) * ((m : K) : G)⁻¹⁻¹ = (ι₀ k : G)
    rw [← Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem hc) (ι₀ k),mul_inv_cancel_right]
  rw [he,hk]
  exact hk'.symm

end ParabolicPair
end Langlands.RealReductive
