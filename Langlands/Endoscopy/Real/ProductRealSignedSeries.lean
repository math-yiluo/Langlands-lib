import Langlands.Endoscopy.Real.ProductRealSignedLocal
import Langlands.Representation.RealReductive.DiscreteSeriesParametrizationProof
import Langlands.Representation.RealReductive.EllipticCartanLocalRepresentations
import Langlands.Representation.RealReductive.FullSliceDiscreteSeriesParametrization
import Langlands.Representation.RealReductive.IdentityComponentConstituentTraceClass

/-! # Realizing the signed alternant at a regular parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup Langlands.Archimedean MeasureTheory
open scoped Classical Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P Q : Finset (h →ₗ[ℝ] ℂ)}
  (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan h)
  (hP : R.IsCartanPositiveSystem h P)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "t" => identityComponentCartanSubalgebra R₀ (R.zeroCartanSubalgebra hI h)
local notation "restr" => R.zeroCartanIdentityComponentRestriction hI h

/-- Roots with positive pairing against the differential on the identity component. -/
def parameterChamber (P : Finset (h →ₗ[ℝ] ℂ)) (lam : h →ₗ[ℝ] ℂ) : Finset (h →ₗ[ℝ] ℂ) :=
  (P ∪ P.image Neg.neg).filter fun α => 0 < (S).rootPairing t (restr lam) (restr α)

include hP in
theorem mem_parameterChamber (lam α : h →ₗ[ℝ] ℂ) :
    α ∈ parameterChamber hc P lam ↔
      R.IsCartanRoot h α ∧ 0 < (S).rootPairing t (restr lam) (restr α) := by
  rw [parameterChamber, Finset.mem_filter, Finset.mem_union, hP.1 α]
  have him : α ∈ P.image Neg.neg ↔ -α ∈ P := by
    constructor
    · intro ha
      obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp ha
      simpa using hβ
    · exact fun ha => Finset.mem_image.mpr ⟨-α,ha,neg_neg α⟩
  rw [him]

include hP in
theorem parameterChamber_eq {lam : h →ₗ[ℝ] ℂ} (hQ : R.IsCartanPositiveSystem h Q)
    (ht : (S).IsCompactCartan t)
    (he : (S).positiveRootsOfForm t (restr lam) = restr '' (Q : Set (h →ₗ[ℝ] ℂ))) :
    parameterChamber hc P lam = Q := by
  have hpos (α : h →ₗ[ℝ] ℂ) (hα : α ∈ Q) : 0 < (S).rootPairing t (restr lam) (restr α) :=
    (show restr α ∈ (S).positiveRootsOfForm t (restr lam) by
      rw [he]
      exact ⟨α,hα,rfl⟩).2
  ext α
  rw [mem_parameterChamber hc hP, hQ.1 α]
  refine ⟨fun ha => ?_, fun ha => ⟨Or.inl ha, hpos α ha⟩⟩
  rcases ha.1 with ha' | ha'
  · exact ha'
  have hneg : restr (-α) = -(restr α) := by
    unfold zeroCartanIdentityComponentRestriction
    rw [map_neg, map_neg]
  have hn := hpos (-α) ha'
  rw [hneg] at hn
  have hpair (β : t →ₗ[ℝ] ℂ) : (S).rootPairing t (restr lam) (-β) =
      -(S).rootPairing t (restr lam) β := by
    simp only [(S).rootPairing_eq_im_apply_corootVector t ht.1, LinearMap.neg_apply, Complex.neg_im]
  rw [hpair] at hn
  exact (not_lt_of_ge ha.2.le (neg_pos.mp hn)).elim

/-- The dimension sign times the sign of the change of positive system. -/
def parameterSign (P : Finset (h →ₗ[ℝ] ℂ)) (lam : h →ₗ[ℝ] ℂ) : ℂ :=
  identityComponentCartanNumeratorSign P (parameterChamber hc P lam) hc

/-- Data on the identity component retaining the parameter and the exact numerator. -/
structure SignedComponentSeries (μ : Measure R.zeroGroup) (η : R.rhoCover h P →* ℂˣ)
    (lam : h →ₗ[ℝ] ℂ) (τ : HilbertRepresentation.{v,w} H) (Φ : (S).zeroGroup → ℂ) : Prop where
  series : (S).IsDiscreteSeriesOfParameter t (restr lam)
    ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) τ
  character : IsRegularCharacterFunction τ (1 : (S).splitComponent →* ℂˣ)
    ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) Φ
  numerator : ComponentNumerator hc hell hP Φ η (parameterSign hc P lam)

private theorem positiveRootsOfForm_eq_dominant
    (groupAux : RealReductiveGroup A G) {tAux : LieSubalgebra ℝ groupAux.lieAlgebra} {lam : tAux →ₗ[ℝ] ℂ}
    {Δ : Set (tAux →ₗ[ℝ] ℂ)} (ht : groupAux.IsCompactCartan tAux) (hΔ : groupAux.IsPositiveSystem tAux Δ)
    (hDom : groupAux.IsDominant tAux Δ lam) (hReg : groupAux.IsRegularParameter tAux lam) :
    groupAux.positiveRootsOfForm tAux lam = Δ := by
  have hNeg (α : tAux →ₗ[ℝ] ℂ) : groupAux.rootPairing tAux lam (-α) = -groupAux.rootPairing tAux lam α := by
    simp only [groupAux.rootPairing_eq_im_apply_corootVector tAux ht.1, LinearMap.neg_apply, Complex.neg_im]
  ext α
  constructor
  · intro hα
    rcases groupAux.mem_or_neg_mem_of_isPositiveSystem ht hΔ hα.1 with h | h
    · exact h
    · have hNonneg := hDom (-α) h
      rw [hNeg] at hNonneg
      exact (not_le_of_gt hα.2 (neg_nonneg.mp hNonneg)).elim
  · intro hα
    have hRoot := IsPositiveSystem.isRoot groupAux tAux hΔ hα
    exact ⟨hRoot, lt_of_le_of_ne (hDom α hα) (hReg α hRoot).symm⟩

theorem parameterSign_ne_zero (P : Finset (h →ₗ[ℝ] ℂ)) (lam : h →ₗ[ℝ] ℂ) :
    parameterSign hc P lam ≠ 0 := by
  unfold parameterSign identityComponentCartanNumeratorSign
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

set_option maxHeartbeats 950000 in
/-- Realize the regular differential, with its chamber determined by strict positivity. -/
theorem exists_signedComponentSeries
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (hReg : R.IsRegularParameter h lam) :
    R.IsCartanPositiveSystem h (parameterChamber hc P lam) ∧
      ∃ (τ : HilbertRepresentation.{v,w} H) (Φ : (S).zeroGroup → ℂ),
        SignedComponentSeries hc hell hP μ η lam τ Φ := by
  let ν := (R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype
  obtain ⟨Q, hQ, ht, hΔ, hDom, hInt, _, hReg₀⟩ :=
    R.exists_identityComponentZeroCartanParameter_of_isRhoCoverDifferential
      hI hc hell hP hη hNo hLam
  have hRegular := hReg₀.mpr hReg
  let Δ := restr '' (Q : Set (h →ₗ[ℝ] ℂ))
  have hΔeq : (S).positiveRootsOfForm t (restr lam) = Δ :=
    positiveRootsOfForm_eq_dominant (S) ht hΔ hDom hRegular
  have hQeq := parameterChamber_eq hc hP hQ ht hΔeq
  refine ⟨hQeq.symm ▸ hQ, ?_⟩
  have hS : (S).IsInnerType := Bridge.isInnerType_identityComponent _ (R.zeroReductive_isInnerType hI)
  have htop := R.zeroGroup_identityComponent_zeroReductive hI
  obtain ⟨τ, hτ⟩ := (S).fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    hS (discreteSeriesParametrization.{u,v,w} (S)) (connectedSpace_connectedComponentOfOne R.zeroGroup)
    htop ν (R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ)
    t (restr lam) ht ⟨Δ, hΔ, hDom, hInt⟩ hRegular
  obtain ⟨χ, Φ, hΦ, hF⟩ := hτ.2.2.2.2.2.2
  have hχ : χ = 1 := by
    ext a
    have ha : a = 1 := Subtype.ext ((S).eq_one_of_mem_zeroGroup_of_mem_splitComponent hS
      (by rw [htop]; exact Subgroup.mem_top _) a.property)
    simp [ha]
  subst χ
  have hFormula : R.HasRestrictedCompactCartanCharacterFormula hI h lam Q Φ := by
    change (S).IsCompactCartanCharacterFormula t (restr lam) Δ Φ
    rw [← hΔeq]
    exact ((S).isDiscreteSeriesCharacterFormula_iff t _ _).mp hF
  refine ⟨τ, Φ, hτ, hΦ, ?_⟩
  rw [parameterSign, hQeq]
  exact signed_of_restrictedFormula hc hell hP hQ hη hLam hFormula

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
