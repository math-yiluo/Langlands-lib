import Langlands.Automorphic.GeneralLinearCanonicalCuspidalFormClassStatement
import Langlands.Automorphic.RealizationSummandClassMap
import Langlands.Global.AdelicGLSplitCentreQuotient

/-! # Canonical `L²` classes of general linear cusp forms

Positive scalar invariance and rational left invariance descend each form to the positive
quotient. The determinant-band comparison gives square integrability, and the canonical
isometry carries the resulting classes to `L²([GL_{r+1}])`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open GroupSchemeFunctions PositiveRealTorus RestrictionSplitCentre

variable (F : Type) [Field F] [NumberField F] (r : ℕ)

local notation "n" => r + 1
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "m" => GeneralLinearGroupPoints.adelicHomeomorph F n

local instance : IsAffine (GLG).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance : Smooth (GLG).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

local notation "T" => canonicalTorus F GLG
local notation "i" => canonicalComponent F GLG
local notation "Γ" => positiveRationalSubgroup F GLG T i
local notation "Q" => PositiveRationalQuotient F GLG T i

variable [CompactSpace (AdeleQuotient F)] (S : CuspidalOperatorRealization F r)

/-- Positive scalar invariance gives descent to the positive quotient for the canonical split
component. -/
theorem hasPositiveDescent_of_isTrivialOnSplitCentre
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) :
    RealizationSummand.HasPositiveDescent F r T i S := by
  intro f
  let f₀ := S.realization.toContinuous f
  let g := fun x : AdelicGroupPoints F GLG =>
    Langlands.Automorphic.ContinuousRationalFunctions.evaluate F n f₀ (m x)
  let stabilizer : Subgroup (AdelicGroupPoints F GLG) :=
    { carrier := {a | ∀ x, g (a * x) = g x}
      one_mem' := fun x => congrArg g (one_mul x)
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc, ha, hb]
      inv_mem' := by
        intro a ha x
        have h := ha (a⁻¹ * x)
        rw [← mul_assoc, mul_inv_cancel, one_mul] at h
        exact h.symm }
  have hcentre : imageSubgroup F T GLG i ≤ stabilizer := by
    intro a ha
    have ha' := (GeneralLinearGroupPoints.mem_splitCentre_iff F n (Nat.succ_pos r) a).2
      ((canonicalSubgroup_eq_imageSubgroup F GLG).symm ▸ ha)
    obtain ⟨b, ⟨t, rfl⟩, hb⟩ := ha'
    intro x
    change Langlands.Automorphic.ContinuousRationalFunctions.evaluate F n f₀ (m (a * x)) = g x
    rw [map_mul, ← hb]
    exact hS _ ⟨rfl, (t : ℝ≥0), NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero t)),
      fun v => PositiveRealIdeles.extensionEmbedding_full F v t⟩ f (m x)
  have hrat : AdelicGroupPoints.rationalSubgroup F GLG ≤ stabilizer := by
    rintro _ ⟨q, rfl⟩ x
    change Langlands.Automorphic.ContinuousRationalFunctions.evaluate F n f₀
      (m (AdelicGroupPoints.rational F GLG q * x)) = g x
    rw [map_mul, GeneralLinearGroupPoints.adelicHomeomorph_rational]
    exact Langlands.Automorphic.ContinuousRationalFunctions.evaluate_rational F n f₀ _ _
  have hg (a : Γ) (x : AdelicGroupPoints F GLG) : g (a.val * x) = g x := by
    have ha : a.val ∈ stabilizer := (sup_le hcentre hrat : Γ ≤ stabilizer) a.property
    exact ha x
  let h : C(Q, ℂ) := ⟨LeftCosetSpace.lift Γ g hg,
    LeftCosetSpace.continuous_lift Γ g hg
      ((Langlands.Automorphic.ContinuousRationalFunctions.continuous_evaluate F n f₀).comp
        (m).continuous)⟩
  refine ⟨h, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change h (LeftCosetSpace.mk Γ ((m).symm x)) = f₀.val.val x
  change Langlands.Automorphic.ContinuousRationalFunctions.evaluate F n f₀ (m ((m).symm x)) = _
  rw [(m).apply_symm_apply]
  rfl

private theorem exists_canonicalFormClass (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (f : S.Space) :
    ∃ φ, IsCanonicalGeneralLinearFormClass F r φ (S.realization.toContinuous f) := by
  let hs := isSplitComponent_canonicalComponent F GLG
  let hi := canonical_characterRestrict_injective F GLG centralSplitTorusCharacter hG
  let := canonical_finiteIndex F GLG hG
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.isCentralSplitTorus.isSplitSubtorus.1
  let := Fintype.ofFinite I
  let hdesc := hasPositiveDescent_of_isTrivialOnSplitCentre F r S hS
  let h := RealizationSummand.descended F r T i S hdesc f
  let hh := RealizationSummand.memLp_descended F r T i S hdesc hi I e hs.1.2 f
  refine ⟨canonicalL2Equiv F GLG (hh.toLp h), ?_⟩
  change IsGeneralLinearFormClass F r T i ((canonicalL2Equiv F GLG).symm
    (canonicalL2Equiv F GLG (hh.toLp h))) (S.realization.toContinuous f)
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact ⟨h, RealizationSummand.descended_pullback F r T i S hdesc f, hh.coeFn_toLp⟩

/-- Each descended form defines a class for the canonical quotient measure. -/
theorem generalLinearCanonicalCuspidalFormClass :
    GeneralLinearCanonicalCuspidalFormClassStatement :=
  fun K _ _ _ d R hR f => exists_canonicalFormClass K d R hR f

end Langlands.Automorphic.DiscreteHeckeIsolation
