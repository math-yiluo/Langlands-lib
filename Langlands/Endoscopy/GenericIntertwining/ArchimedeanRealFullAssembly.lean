import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealEvenAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFullLevi
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointSemisimple

/-! # Real full orthogonal Levi parameters and the middle reflection -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RealLevi

open Langlands.Weil.Archimedean Langlands.RealReductive MeasureTheory
open Langlands.Endoscopy.Real Langlands.Endoscopy.Real.TemperedParameter
open Langlands.Endoscopy.Parameter ClassicalForm ClassicalAdjoint ArchimedeanGLFactor
open Langlands.Shimura Langlands.Archimedean SmoothModel
open SplitBC (cutLabel)
open ArchimedeanClassical (component)
open scoped _root_.Matrix _root_.InnerProductSpace

universe w
variable {m : ℕ} {η : Bool}

section Reflection

variable (ψ : StandardParameter (evenStandard m η))

/-- Apply the outer component to the connected coordinate of the Weil section. -/
def reflectSection : (evenStandard m η).Section :=
  ⟨{ toFun := fun w => ⟨(evenStandard m η).dualOuter (-1) (ψ.sectionMap.val w).left, w⟩
     map_one' := by rw [map_one, SemidirectProduct.one_left, map_one]; rfl
     map_mul' := by
       intro w v
       have hw : (ψ.sectionMap.val w).right = w := DFunLike.congr_fun ψ.sectionMap.property w
       rw [map_mul, SemidirectProduct.mul_left, hw, map_mul, StandardParameter.weilAction_comm]
       rfl }, rfl⟩

private theorem image_reflectSection :
    ∃ a : ComplexGL (evenStandard m η).degree, ∀ w,
      StandardClassical.image (reflectSection ψ) w = a * ψ.toGL.val w * a⁻¹ := by
  let E := EvenOrthogonal.component m (1 : ℂˣ)
  refine ⟨orthogonalGL m (E (-1)), fun w => ?_⟩
  let x : EvenOrthogonal.dual m := (ψ.sectionMap.val w).left
  let c := (evenStandard m η).discriminant w
  have hw : (ψ.sectionMap.val w).right = w := DFunLike.congr_fun ψ.sectionMap.property w
  change orthogonalGL m ((MulAut.conjNormal (E (-1)) x).val * E c) =
    orthogonalGL m (E (-1)) * orthogonalGL m (x.val *
      E ((evenStandard m η).discriminant (ψ.sectionMap.val w).right)) * (orthogonalGL m (E (-1)))⁻¹
  rw [hw, ← map_inv, ← map_mul, ← map_mul, MulAut.conjNormal_apply]
  have hc : (E (-1))⁻¹ * E c = E c * (E (-1))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, mul_comm]
  rw [mul_assoc _ (E (-1))⁻¹, hc, ← mul_assoc, mul_assoc (E (-1)) x.val]

private theorem reflectSection_properties :
    IsL (k := .archimedean) (W := RealWeil) (StandardClassical.image (reflectSection ψ)) ∧
    BoundedOnWeil (StandardClassical.image (reflectSection ψ)) := by
  obtain ⟨a, ha⟩ := image_reflectSection ψ
  let f := StandardClassical.image (reflectSection ψ)
  have hb : IsCompact (closure (Set.range (fun w => ψ.toGL.val w))) := ψ.bounded
  have hk := hb.image (show Continuous (fun x => a * x * a⁻¹) by fun_prop)
  have hf : IsCompact (closure (Set.range f)) := by
    refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
    rintro _ ⟨w, rfl⟩
    exact ⟨_, subset_closure ⟨w, rfl⟩, (ha w).symm⟩
  refine ⟨⟨?_, ?_, ?_⟩, hf⟩
  · intro w
    refine isSemisimple_of_zpow_mem (f w) hf (fun n => subset_closure ⟨w ^ n, map_zpow f w n⟩)
  · change Continuous f
    have hψ : Continuous (fun w => ψ.toGL.val w) := ψ.admissible.2.1
    rw [show ⇑f = _ from funext ha]
    exact (continuous_const.mul hψ).mul continuous_const
  · intro i j
    exact ⟨MvPolynomial.C ((f 1).val i j), fun d => by rw [MvPolynomial.eval_C]; rfl⟩

/-- A bounded representative of the same full-dual class, with reflected cocycle. -/
def reflectResidual : StandardParameter (evenStandard m η) :=
  ⟨reflectSection ψ, (reflectSection_properties ψ).1, (reflectSection_properties ψ).2⟩

theorem reflectResidual_equiv : StandardParameter.Equiv ψ (reflectResidual ψ) := by
  refine ⟨-1, 1, fun w => ?_⟩
  rw [one_mul, map_one, mul_one]
  rfl

theorem evenImage_reflectResidual (w : RealWeil) :
    evenImage (reflectResidual ψ) w = evenAction false (evenImage ψ w) := by
  exact evenInclusion_outer (m := m) (η := η) (-1) (ψ.sectionMap.val w).left

end Reflection

variable (c : EvenOrthogonal.Cuts m)

theorem realEvenAssembly_reflect (φ : ∀ i : c.widen.ends,
    LRep .archimedean RealWeil (c.widen.width i))
    (ψ : StandardParameter (evenStandard (m - c.last) η)) (w : RealWeil) :
    (realEvenAssembly c φ (reflectResidual ψ)).toFun w =
      evenAction false ((realEvenAssembly c φ ψ).toFun w) := by
  change evenDualMatrix c (fun i => (φ i).val w, evenImage (reflectResidual ψ) w) =
    evenAction false (evenDualMatrix c (fun i => (φ i).val w, evenImage ψ w))
  rw [evenImage_reflectResidual, evenAction_matrix]

theorem epsilonTwist_parameter (hR : ReflectionStatement.{w})
    {σ : HilbertRepresentation.{0,w} (evenSO m (!η) ℝ)}
    {ψ : StandardParameter (evenStandard m η)} (hψ : IsEvenParameter m η σ ψ) :
    IsEvenParameter m η (σ.comap (epsilonTwist m (!η) ℝ).toMonoidHom
      (continuous_epsilonTwist _ _ _)) (reflectResidual ψ) := by
  refine hR m η (epsilon m (!η) ℝ) σ
    (σ.comap (epsilonTwist m (!η) ℝ).toMonoidHom (continuous_epsilonTwist _ _ _))
    (LinearIsometryEquiv.refl ℂ σ.Space) ?_ _
    (hψ.of_param (reflectResidual_equiv ψ))
  intro g g' hg x
  have e : g' = epsilonTwist m (!η) ℝ g := Subtype.ext hg
  subst g'
  change σ.action g x = σ.action ((epsilonTwist m (!η) ℝ).symm (epsilonTwist m (!η) ℝ g)) x
  rw [MulEquiv.symm_apply_apply]

variable (η)

set_option quotPrecheck false in
local notation "P₀" => (specialFlag m (!η) ℝ (isPositive_ofStar_realMatrix _)
  (cutLabel .sp c.widen) (evenPerm_widen m (!η) c)).pair
set_option quotPrecheck false in
local notation "L₀" => (evenRealized m (!η) ℝ (isPositive_ofStar_realMatrix _)).fullLevi P₀
  (even_stable_parabolic c (!η) (isPositive_ofStar_realMatrix _))
set_option quotPrecheck false in
local notation "C₀" => (evenRealized m (!η) ℝ (isPositive_ofStar_realMatrix _)).leviCharts P₀
  (even_stable_parabolic c (!η) (isPositive_ofStar_realMatrix _))
set_option quotPrecheck false in
local notation "e₀" =>
  evenLeviEquiv c (!η) (isPositive_ofStar_realMatrix _) (fun _ a => star_trivial a)
set_option quotPrecheck false in
local notation "β₀" => (epsilonTwist (m - c.last) (!η) ℝ).toMonoidHom

/-- Two SO representations carry bounded Levi parameters interchanged by the dual
middle reflection, with no change of basis on the GL blocks. -/
def IsOuterPair (π π' : HilbertRepresentation.{0,w} (P₀).leviSubgroup) : Prop :=
  ∃ Φ Ψ, IsEvenLeviParameter η c π Φ ∧ IsEvenLeviParameter η c π' Ψ ∧
    Φ.Bounded ∧ Ψ.Bounded ∧ ∀ w, Ψ.toFun w = evenAction false (Φ.toFun w)

/-- Reflect an assigned parameter along the outer action on the block realization. -/
theorem IsEvenLeviParameter.reflect_of_model (hGL : TemperedGLParameterStatement.{w})
    (hR : ReflectionStatement.{w})
    {π π' : HilbertRepresentation.{0,w} (P₀).leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (evenLevel c (!η))
      (if !η then .split else .orthogonal) component}
    (h : IsEvenLeviParameter η c π Φ) (hu : π'.IsUnitary) (hi : π'.IsIrreducible)
    [MeasurableSpace (specialRealLevi m (!η) c).zeroGroup]
    [BorelSpace (specialRealLevi m (!η) c).zeroGroup]
    (μ : Measure (specialRealLevi m (!η) c).zeroGroup) [μ.IsHaarMeasure]
    (ht : IsTempered (specialRealLevi m (!η) c) π' μ)
    (hmodel : ∀ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0,w}
        (GL (Fin (c.widen.width k)) ℝ))
      (σ : HilbertRepresentation.{0,w} (evenSO (m - c.last) (!η) ℝ)),
      IsHilbertBlockModel _ _ e₀ π τ σ →
        IsHilbertBlockModel _ _ e₀ π' τ (σ.comap β₀ (continuous_epsilonTwist _ _ _))) :
    ∃ Ψ, IsEvenLeviParameter η c π' Ψ ∧ Ψ.Bounded ∧
      ∀ w, Ψ.toFun w = evenAction false (Φ.toFun w) := by
  obtain ⟨τ, σ, φ, ψ, hB, hτ, _, hψ, rfl⟩ := h
  have hB' := hmodel τ σ hB
  have hσ' := (specialReal_blocks_of_isTempered c (!η) hGL hu hi hB' μ ht).2
  have hΨ : IsEvenLeviParameter η c π' (realEvenAssembly c φ (reflectResidual ψ)) :=
    ⟨τ, _, φ, _, hB', hτ, hσ', epsilonTwist_parameter hR hψ, rfl⟩
  exact ⟨_, hΨ, hΨ.bounded c, realEvenAssembly_reflect c φ ψ⟩

theorem isOuterPair_of_model (hGL : TemperedGLParameterStatement.{w})
    (hE : ExistenceStatement.{w}) (hR : ReflectionStatement.{w})
    (π π' : HilbertRepresentation.{0,w} (P₀).leviSubgroup)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (hu' : π'.IsUnitary) (hi' : π'.IsIrreducible)
    [MeasurableSpace (specialRealLevi m (!η) c).zeroGroup]
    [BorelSpace (specialRealLevi m (!η) c).zeroGroup]
    (μ : Measure (specialRealLevi m (!η) c).zeroGroup) [μ.IsHaarMeasure]
    (ht : IsTempered (specialRealLevi m (!η) c) π μ)
    (ht' : IsTempered (specialRealLevi m (!η) c) π' μ)
    (hmodel : ∀ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0,w}
        (GL (Fin (c.widen.width k)) ℝ))
      (σ : HilbertRepresentation.{0,w} (evenSO (m - c.last) (!η) ℝ)),
      IsHilbertBlockModel _ _ e₀ π τ σ →
        IsHilbertBlockModel _ _ e₀ π' τ (σ.comap β₀ (continuous_epsilonTwist _ _ _))) :
    IsOuterPair η c π π' := by
  obtain ⟨Φ, hΦ, hb⟩ := exists_isEvenLeviParameter (η := η) c hGL hE π hu hi μ ht
  obtain ⟨Ψ, hΨ, hb', he⟩ := hΦ.reflect_of_model η c hGL hR (π' := π') hu' hi' μ ht' hmodel
  exact ⟨Φ, Ψ, hΦ, hΨ, hb, hb', he⟩

set_option maxHeartbeats 800000 in
/-- On irreducible restriction both parameters occur on the restriction itself.
Otherwise they occur on the two exchanged orthogonal summands. -/
theorem fullReal_parameter_cases (hGL : TemperedGLParameterStatement.{w})
    (hE : ExistenceStatement.{w}) (hR : ReflectionStatement.{w})
    (π : HilbertRepresentation.{0,w} L₀) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialRealLevi m (!η) c).zeroGroup]
    [BorelSpace (specialRealLevi m (!η) c).zeroGroup]
    [MeasurableSpace L₀] [BorelSpace L₀]
    (μ : Measure (specialRealLevi m (!η) c).zeroGroup) [μ.IsHaarMeasure]
    (hπ : (C₀).Tempered π (specialRealLevi m (!η) c) μ
      ((IsometryModel.full (evenModel m (!η) ℝ
        (isPositive_ofStar_realMatrix _))).maximalCompact.subgroupOf L₀)) :
    (((C₀).onSubgroup π).IsIrreducible ∧ IsOuterPair η c ((C₀).onSubgroup π) ((C₀).onSubgroup π)) ∨
    ∃ (V : Submodule ℂ π.Space) (hV : (C₀).Constituent π V) (hW : (C₀).Constituent π Vᗮ),
      V.map (π.action (C₀).ε).toLinearMap = Vᗮ ∧ Vᗮ.map (π.action (C₀).ε).toLinearMap = V ∧
      IsOuterPair η c ((C₀).part π hV) ((C₀).part π hW) := by
  have hc := levi_tempered_cases (evenRealized m (!η) ℝ (isPositive_ofStar_realMatrix _)) P₀
      (even_stable_parabolic c (!η) (isPositive_ofStar_realMatrix _)) π hπ hπi
  rcases hc with
    ⟨hirr, ht⟩ | ⟨V, hV, hW, h₁, h₂, iV, tV, iW, tW⟩
  · have hu : ((C₀).onSubgroup π).IsUnitary := fun g => hπ.1 _
    refine Or.inl ⟨hirr, isOuterPair_of_model η c hGL hE hR _ _ hu hirr hu hirr μ ht ht ?_⟩
    exact fun _ _ hB => onSubgroup_outer (fun _ a => star_trivial a) hπ.1 hB
  · have huV := (C₀).part_unitary π hπ.1 hV
    have huW := (C₀).part_unitary π hπ.1 hW
    refine Or.inr ⟨V, hV, hW, h₁, h₂,
      isOuterPair_of_model η c hGL hE hR _ _ huV iV huW iW μ tV tW ?_⟩
    exact fun _ _ hB => part_outer (fun _ a => star_trivial a) hπ.1 hV hW h₁ hB

end Langlands.Endoscopy.GenericIntertwining.RealLevi
