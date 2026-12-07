import Langlands.Representation.NormalizedIntertwining.SegmentReversalFactors
import Langlands.Representation.NormalizedIntertwining.SegmentReversalIntegralInStages

/-! Normalization of the simultaneous reversal in the convergence chamber. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory
open scoped TensorProduct

universe uF uV

private theorem inv_smul_eq_of_normalizing_relation {M : Type*} [AddCommGroup M] [Module ℂ M]
    {a b d d₀ : ℂ} {X Y : M} (h : (a * d₀) • Y = (d * b) • X)
    (ha : a ≠ 0) (hd : d ≠ 0) (hd₀ : d₀ ≠ 0) :
    d⁻¹ • Y = (b / a) • (d₀⁻¹ • X) := by
  have h' : (a * d₀) • Y = d • (b • X) := by rw [smul_smul, h]
  calc
    d⁻¹ • Y = (a * d₀)⁻¹ • (b • X) :=
      inv_smul_eq_of_cocycle h'.symm hd (mul_ne_zero ha hd₀)
    _ = _ := by
      rw [smul_smul, smul_smul]
      congr 1
      field_simp

theorem RationalFamily.value_eq_smul_of_normalizing_relation
    {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
    {N : ℕ} {B B' : BlockShape N} {ρ : Blocks.{uF, uV} T B} {ρ' : Blocks.{uF, uV} T B'}
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} {P P₀ : RationalFamily ρ ρ' θ θ'}
    {s : ι → ℂ} {a b : ℂ} (h : (a * P₀.denAt s) • P.num s = (P.denAt s * b) • P₀.num s)
    (ha : a ≠ 0) (hP : P.IsRegularAt s) (hP₀ : P₀.IsRegularAt s) :
    P.value s = (b / a) • P₀.value s :=
  inv_smul_eq_of_normalizing_relation h ha hP hP₀

private theorem tensorMap_smul {ι : Type*} [Fintype ι] {U V : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : ∀ i, U i →ₗ[ℂ] V i) (c : ι → ℂ) :
    PiTensorProduct.map (fun i => c i • A i) = (∏ i, c i) • PiTensorProduct.map A := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  change PiTensorProduct.map (fun i => c i • A i) (PiTensorProduct.tprod ℂ v) =
    (∏ i, c i) • PiTensorProduct.map A (PiTensorProduct.tprod ℂ v)
  rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ c (fun i => A i (v i))

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T₀" => F.canonicalTopologicalData
local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
/-- Scaling each local reversal scales the induced reversal by the product of the scalars. -/
theorem segmentReversalMapInStages_smul (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T₀ n k π a) (c : Fin m → ℂ) :
    let M := @segmentReversalMapInStages.{uF, uV} p _ F T₀ m n k π a t
    M (fun i => c i • A i) = (∏ i, c i) • M A := by
  let := F.canonicalTopologicalData.topology
  let E := @segmentInductionStages.{uF, uV} p _ F T₀ m n k π a t
  let H := @segmentReverseInductionStages.{uF, uV} p _ F T₀ m n k π a t
  let D := @segmentInnerBlocks.{uF, uV} p _ F T₀ m n k π a
  let D' := @segmentInnerBlocks.{uF, uV} p _ F T₀ m n k π (fun i j => a i j.rev)
  let R := @segmentLocalReversalInStages.{uF, uV} p _ F T₀ m n k π a
  let C := @segmentLocalReverseShapeEquiv.{uF, uV} p _ F T₀ m n k π
  let A' : SegmentLocalReversal.{uF, uV} T₀ n k π a := fun i => c i • A i
  let M := @segmentReversalInducedMap.{uF, uV} p _ F T₀ m n k π a t
  have hR (i : Fin m) : (R A' i).toLinearMap = c i • (R A i).toLinearMap := by
    apply LinearMap.ext
    intro f
    change (C i (a i)).toLinearEquiv (c i • A i f) =
      c i • (C i (a i)).toLinearEquiv (A i f)
    exact map_smul _ _ _
  have hM (f : induced T₀ C₀ D t) : M A' f = (∏ i, c i) • M A f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change inducedEval (T := T₀) (B := C₀) (π := D') (s := t) (M A' f) g =
      (∏ i, c i) • inducedEval (T := T₀) (B := C₀) (π := D') (s := t) (M A f) g
    let v := inducedEval (T := T₀) (B := C₀) (π := D) (s := t) f g
    let ev := @inducedEval_inducedBlockMap.{uF, max uF uV} p _ F T₀ _ C₀ D D'
    let h₁ := ev (R A') t f g
    let h₂ := ev (R A) t f g
    let h₃ := congrArg (fun L => PiTensorProduct.map L v) (funext hR)
    let h₄ := DFunLike.congr_fun (tensorMap_smul (fun i => (R A i).toLinearMap) c) v
    exact h₁.trans (h₃.trans (h₄.trans (congrArg ((∏ i, c i) • ·) h₂.symm)))
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change H.symm (M A' (E f)) = (∏ i, c i) • H.symm (M A (E f))
  exact (congrArg (fun y => H.symm y) (hM (E f))).trans (H.symm.toLinearEquiv.map_smul _ _)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1000000 in
/-- Multiplication by the simultaneous normalizing ratio agrees with inducing the
local integrals multiplied by their own normalizing ratios. -/
theorem segmentReversal_normalized_inStages
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
    {L : Fin (B₀).length → Fin (B₀).length → _root_.Polynomial ℂ}
    {e : Fin (B₀).length → Fin (B₀).length → ℂˣ × ℤ}
    {L' : ∀ i : Fin m, Fin (S₀ i).length → Fin (S₀ i).length → _root_.Polynomial ℂ}
    {e' : ∀ i : Fin m, Fin (S₀ i).length → Fin (S₀ i).length → ℂˣ × ℤ}
    (hf : IsInversionPairFactors.{uF, uV} F ψ ν (B := B₀)
      w (segmentBlocks.{uF, max uF uV} T₀ (n := n) k π) L e)
    (hf' : ∀ i : Fin m, IsInversionPairFactors.{uF, uV} F ψ ν (B := S₀ i)
      Fin.revPerm (segmentLocalBlocks.{uF, uV} T₀ n k π i) (L' i) (e' i))
    (A₀ : SegmentLocalReversal.{uF, uV} T₀ n k π a)
    (hA₀ : letI := F.canonicalTopologicalData.topology
      letI : MeasurableSpace F.Carrier := borel F.Carrier
      ∀ i : Fin m, IsIntertwiningIntegral.{uF, max uF uV} (T := T₀) (B := S₀ i) ν.val.measure
        Fin.revPerm (segmentLocalBlocks.{uF, uV} T₀ n k π i) (a i) (A₀ i))
    (M₀ : InducedMap.{uF, max uF uV} T₀ B₀
      (segmentBlocks.{uF, max uF uV} T₀ (n := n) k π) (segmentParametersWithOffsets k a t)
      (B' := permutedShape B₀ w)
      (permutedBlocks (T := T₀) (B := B₀) w (segmentBlocks.{uF, max uF uV} T₀ (n := n) k π))
      (permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)))
    (hM₀ : letI := F.canonicalTopologicalData.topology
      letI : MeasurableSpace F.Carrier := borel F.Carrier
      IsIntertwiningIntegral.{uF, max uF uV} (T := T₀) (B := B₀) ν.val.measure
        w (segmentBlocks.{uF, max uF uV} T₀ (n := n) k π)
        (segmentParametersWithOffsets k a t) M₀) :
    let s := segmentParametersWithOffsets k a t
    let c (i : Fin m) :=
      normalizingDenominator T₀ Fin.revPerm (L' i) (e' i) (a i) /
        normalizingNumerator T₀ Fin.revPerm (L' i) (a i)
    (normalizingDenominator T₀ w L e s / normalizingNumerator T₀ w L s) • M₀ =
      segmentReversalMapInStages.{uF, uV} T₀ n k π a t (fun i => c i • A₀ i) := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := PadicField.TopologicalData.valuativeRel T₀
  let := PadicField.TopologicalData.localField T₀
  have : SecondCountableTopology F.Carrier := PadicField.TopologicalData.secondCountableTopology T₀
  have : SigmaFinite ν.val.measure := inferInstance
  let s := segmentParametersWithOffsets k a t
  let c (i : Fin m) :=
    normalizingDenominator T₀ Fin.revPerm (L' i) (e' i) (a i) /
      normalizingNumerator T₀ Fin.revPerm (L' i) (a i)
  obtain ⟨hnum, hden⟩ := normalizingFactors_segmentReversal.{uF, uV} ψ ν n k π hf hf' a t
  have hc : normalizingDenominator T₀ w L e s / normalizingNumerator T₀ w L s = ∏ i, c i := by
    rw [hnum, hden, Finset.prod_div_distrib]
    rfl
  let hI := segmentReversal_integral_inStages.{uF, uV} T₀ n k π ν.val.measure
    (inferInstance : BorelSpace F.Carrier) a t hπ A₀ hA₀ M₀ hM₀
  let hS := segmentReversalMapInStages_smul.{uF, uV} n k π a t A₀ c
  change (normalizingDenominator T₀ w L e s / normalizingNumerator T₀ w L s) • M₀ = _
  exact (congrArg₂ (· • ·) hc hI).trans hS.symm

end Langlands.NormalizedIntertwining
