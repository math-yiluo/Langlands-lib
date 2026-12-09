import Langlands.Representation.Shahidi.LeviCoefficientFunctionalEquation
import Langlands.Representation.Shahidi.LeviJacquetStabilizationProof

/-!
# Local coefficients on the reversed normalized product

Reindexing the ambient rank realizes a two-block operator as a map to the
normalized product with the opposite order of the two inducing factors.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {m n : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel _

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (s : ℂ)

local notation "T" => F.canonicalTopologicalData
local notation "hm" => Nat.add_one_pos m
local notation "hn" => Nat.add_one_pos n
local notation "eG" => swapRank (m + 1) (n + 1) F.Carrier
local notation "Source" => PadicField.TopologicalData.ShahidiSourceSpace T hm hn s π₁ π₂
local notation "Reversed" => PadicField.TopologicalData.ShahidiSourceSpace T hn hm (-s) π₂ π₁
local notation "sourceEval" => PadicField.TopologicalData.shahidiSourceEval T hm hn s π₁ π₂
local notation "targetEval" => PadicField.TopologicalData.shahidiTargetEval T hm hn s π₁ π₂

private abbrev Swap :=
  ((T).shahidiSource hm hn s π₁ π₂).IntertwiningMap ((T).shahidiTarget hm hn s π₁ π₂)

set_option maxHeartbeats 800000 in
/-- Regard the target of an intertwiner as the ordered induction of the reversed pair. -/
def shahidiIntertwinerToReversed (A : Swap F π₁ π₂ s) :
    ((T).shahidiSource hm hn s π₁ π₂).IntertwiningMap
      (((T).shahidiSource hn hm (-s) π₂ π₁).comp (eG).symm.toMonoidHom) where
  toLinearMap := ((T).shahidiTargetReversedSourceEquiv s π₁ π₂).toLinearMap.comp A.toLinearMap
  isIntertwining' g := by
    let E := (T).shahidiTargetReversedSourceEquiv s π₁ π₂
    apply LinearMap.ext
    intro f
    change E (A ((T).shahidiSource hm hn s π₁ π₂ g f)) =
      (T).shahidiSource hn hm (-s) π₂ π₁ ((eG).symm g) (E (A f))
    have h := Representation.IntertwiningMap.isIntertwining _ _
      E.toIntertwiningMap ((eG).symm g) (A f)
    change E ((T).shahidiTarget hm hn s π₁ π₂ ((eG) ((eG).symm g)) (A f)) =
      (T).shahidiSource hn hm (-s) π₂ π₁ ((eG).symm g) (E (A f)) at h
    rw [MulEquiv.apply_symm_apply] at h
    rw [Representation.IntertwiningMap.isIntertwining _ _ A]
    exact h

variable (A : Swap F π₁ π₂ s)

/-- In the reversed model the operator has its original target values at reindexed points. -/
theorem shahidiIntertwinerToReversed_eval
    (f : Source) (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
    (T).shahidiSourceEval hn hm (-s) π₂ π₁ (shahidiIntertwinerToReversed F π₁ π₂ s A f) g =
      targetEval (A f) (eG g) :=
  (T).shahidiTargetReversedSourceEquiv_eval s π₁ π₂ (A f) g

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
  (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)

set_option maxHeartbeats 1500000 in
/-- At a convergent parameter the coefficient equation is a scalar pullback
identity between the normalized product and the normalized reversed product. -/
theorem isLeviLocalCoefficientAt_iff_reversed
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂)
    (J : Source →ₗ[ℂ] ℂ) (Jr : Reversed →ₗ[ℂ] ℂ)
    (hJ : (T).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μJ J)
    (hJr : (T).IsLeviSourceJacquetFunctional (-s) π₂ π₁ ψ ℓ₂ ℓ₁ μJ' Jr)
    (hA : ∀ f : Source, HasIntertwiningIntegral (m + 1) (n + 1)
      (pairRepresentation hm hn π₁ π₂) μ (sourceEval f)
      (fun x => pairFlip.symm (targetEval (A f) x)))
    (c : ℂ) :
    IsLeviLocalCoefficientAt m n ψ (pairRepresentation hm hn π₁ π₂)
      (pairFunctional ℓ₁ ℓ₂) (pairFunctional ℓ₁ ℓ₂) μ μJ μJ'
      ((T).shahidiSourceFunctions π₁ π₂ s) c ↔
      c ≠ 0 ∧ c • Jr.comp (shahidiIntertwinerToReversed F π₁ π₂ s A).toLinearMap = J := by
  let E := (T).shahidiTargetReversedSourceEquiv s π₁ π₂
  let J' := Jr.comp E.toLinearMap
  have hJ' := (T).isLeviTargetJacquetFunctional_of_reversedSource s π₁ π₂ ψ ℓ₁ ℓ₂ μJ' Jr hJr
  have h (f : Source) := satisfiesLeviLocalCoefficientEquation_iff_forms F π₁ π₂ ψ
    μ μJ μJ' ℓ₁ ℓ₂ s h₁ h₂ J J' hJ hJ' f (A f) (hA f) c
  constructor
  · intro hc
    have hs (f : Source) := (h f).mp (hc (sourceEval f) ⟨f, rfl⟩)
    exact ⟨(hs 0).1, LinearMap.ext fun f => (hs f).2⟩
  · rintro ⟨hc, hcomp⟩ _ ⟨f, rfl⟩
    exact (h f).mpr ⟨hc, LinearMap.congr_fun hcomp f⟩

end Langlands.Shahidi
