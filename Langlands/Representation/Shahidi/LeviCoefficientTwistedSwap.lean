import Langlands.Representation.Shahidi.LeviCoefficientOrderedSwap
import Langlands.Representation.Category.Twist

/-!
# Local coefficients on the reversed twisted inducing pair

The normalized product on the target uses the same determinant twists on each
factor as the source, with their order exchanged.
-/

noncomputable section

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
local notation "σ₁" => twist (PadicField.TopologicalData.determinantComplexPower T (m + 1) (s / 2)) π₁
local notation "σ₂" => twist (PadicField.TopologicalData.determinantComplexPower T (n + 1) (-(s / 2))) π₂
local notation "πr" => PadicField.TopologicalData.shahidiSource T hn hm (-s) π₂ π₁
local notation "ρr" => twoBlockInduced F n m σ₂ σ₁
local notation "Source" => PadicField.TopologicalData.ShahidiSourceSpace T hm hn s π₁ π₂
local notation "Reversed" => PadicField.TopologicalData.ShahidiSourceSpace T hn hm (-s) π₂ π₁
local notation "eG" => reindex (R := F.Carrier) (finCongr (Nat.add_comm (m + 1) (n + 1)))

private theorem reversedTwistedPair_eq :
    (T).shahidiTwistedPair (-s) π₂ π₁ = pairFamily σ₂ σ₁ := by
  unfold PadicField.TopologicalData.shahidiTwistedPair
  have h : (-s) / 2 = -(s / 2) := by ring
  rw [h, neg_neg]

private def reversedTwistedPairEquiv : (πr).Equiv ρr :=
  (T).normalizedProductInducedEquiv (twoBlockShape n m)
    (fun i => equivOfRepresentationEq (congrFun (reversedTwistedPair_eq F π₁ π₂ s) i))

set_option maxHeartbeats 800000 in
private theorem reversedTwistedPairEquiv_eval (f : Reversed)
    (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
    twoBlockEval F n m σ₂ σ₁ (reversedTwistedPairEquiv F π₁ π₂ s f) g =
      (T).shahidiSourceEval hn hm (-s) π₂ π₁ f g := by
  change PiTensorProduct.map (fun i => (LinearMap.id : pairCarrier V₂ V₁ i →ₗ[ℂ] _))
    ((T).shahidiSourceEval hn hm (-s) π₂ π₁ f g) = _
  rw [PiTensorProduct.map_id, LinearMap.id_apply]

private abbrev Swap :=
  ((T).shahidiSource hm hn s π₁ π₂).IntertwiningMap ((T).shahidiTarget hm hn s π₁ π₂)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two-block operator between the ordered products of the two fixed
determinant twists, in their original and reversed order. -/
def shahidiTwistedPairSwap (A : Swap F π₁ π₂ s) :
    (twoBlockInduced F m n σ₁ σ₂).IntertwiningMap ((ρr).comp (eG).toMonoidHom) where
  toLinearMap := (reversedTwistedPairEquiv F π₁ π₂ s).toLinearEquiv.toLinearMap.comp
    (shahidiIntertwinerToReversed F π₁ π₂ s A).toLinearMap
  isIntertwining' g := by
    let B := shahidiIntertwinerToReversed F π₁ π₂ s A
    let E := reversedTwistedPairEquiv F π₁ π₂ s
    have hg : (swapRank (m + 1) (n + 1) F.Carrier).symm g = eG g := by
      ext i j
      rfl
    apply LinearMap.ext
    intro f
    let f' : Source := f
    have hB := Representation.IntertwiningMap.isIntertwining _ _ B g f'
    change B ((T).shahidiSource hm hn s π₁ π₂ g f') =
      πr ((swapRank (m + 1) (n + 1) F.Carrier).symm g) (B f') at hB
    rw [hg] at hB
    exact (congrArg E hB).trans
      (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap (eG g) (B f'))

variable (A : Swap F π₁ π₂ s)

set_option maxHeartbeats 800000 in
/-- Evaluation in the reversed ordered twists is the original target
evaluation at the reindexed point. -/
theorem shahidiTwistedPairSwap_eval (f : TwoBlockInducedCarrier F m n σ₁ σ₂)
    (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
    twoBlockEval F n m σ₂ σ₁ (shahidiTwistedPairSwap F π₁ π₂ s A f) g =
      (T).shahidiTargetEval hm hn s π₁ π₂ (A f) (swapRank (m + 1) (n + 1) F.Carrier g) :=
  (reversedTwistedPairEquiv_eval F π₁ π₂ s _ g).trans
    (shahidiIntertwinerToReversed_eval F π₁ π₂ s A f g)

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
  (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- For a convergent weak integral, the pointwise local coefficient is the
inverse of the pullback scalar between the normalized Jacquet forms. -/
theorem isLeviLocalCoefficientAt_iff_twistedPairSwap
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂)
    (J : TwoBlockInducedCarrier F m n σ₁ σ₂ →ₗ[ℂ] ℂ)
    (Jr : TwoBlockInducedCarrier F n m σ₂ σ₁ →ₗ[ℂ] ℂ)
    (hJ : (T).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μJ J)
    (hJr : ∀ f, HasLeviJacquetIntegral n m ψ (pairFunctional ℓ₂ ℓ₁) μJ'
      (twoBlockEval F n m σ₂ σ₁ f) (Jr f))
    (hA : ∀ f : TwoBlockInducedCarrier F m n σ₁ σ₂,
      HasIntertwiningIntegral (m + 1) (n + 1) (pairRepresentation hm hn π₁ π₂) μ
        (twoBlockEval F m n σ₁ σ₂ f)
        (fun x => pairFlip.symm ((T).shahidiTargetEval hm hn s π₁ π₂ (A f) x)))
    (c : ℂ) :
    IsLeviLocalCoefficientAt m n ψ (pairRepresentation hm hn π₁ π₂)
      (pairFunctional ℓ₁ ℓ₂) (pairFunctional ℓ₁ ℓ₂) μ μJ μJ'
      ((T).shahidiSourceFunctions π₁ π₂ s) c ↔
      c ≠ 0 ∧ Jr.comp (shahidiTwistedPairSwap F π₁ π₂ s A).toLinearMap = c⁻¹ • J := by
  let E := reversedTwistedPairEquiv F π₁ π₂ s
  let Jrev : Reversed →ₗ[ℂ] ℂ := Jr.comp E.toLinearEquiv.toLinearMap
  have hr : (T).IsLeviSourceJacquetFunctional (-s) π₂ π₁ ψ ℓ₂ ℓ₁ μJ' Jrev := by
    intro f
    have h := hJr (E f)
    rw [show twoBlockEval F n m σ₂ σ₁ (E f) =
        (T).shahidiSourceEval hn hm (-s) π₂ π₁ f from
      funext (reversedTwistedPairEquiv_eval F π₁ π₂ s f)] at h
    exact h
  rw [isLeviLocalCoefficientAt_iff_reversed F π₁ π₂ s A ψ μ μJ μJ' ℓ₁ ℓ₂ h₁ h₂
    J Jrev hJ hr hA]
  change (_ ∧ c • Jr.comp (shahidiTwistedPairSwap F π₁ π₂ s A).toLinearMap = J) ↔ _
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨hc, h⟩
    exact ⟨hc, by rw [h, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

end Langlands.Shahidi
