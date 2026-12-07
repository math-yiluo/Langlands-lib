import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentScalarSlice
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.Classification.TwoSupercuspidalProductStructureStatement
import Langlands.Representation.Shahidi.TensorBridge

/-! # Two-block induction on Shahidi's balanced parameter line -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

/-- The two exponents in Shahidi's one-parameter induction. -/
def balancedTwoBlockParameter (z : ℂ) : Fin 2 → ℂ :=
  ![z / 2, -(z / 2)]

/-- The balanced parameter line as a continuous linear map. -/
def balancedTwoBlockParameterCLM : (Unit → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  let l := (2 : ℂ)⁻¹ • (ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℂ] ℂ)
  ContinuousLinearMap.pi fun i => ![l, -l] i

theorem balancedTwoBlockParameterCLM_apply (z : Unit → ℂ) :
    balancedTwoBlockParameterCLM z = balancedTwoBlockParameter (z ()) := by
  funext i
  fin_cases i <;>
    simp [balancedTwoBlockParameterCLM, balancedTwoBlockParameter, div_eq_mul_inv, mul_comm]

/-- The difference of the balanced exponents is the original parameter. -/
theorem adjacentDifference_balancedTwoBlockParameterCLM (z : Unit → ℂ) :
    adjacentDifference (0 : Fin 2) 1 (balancedTwoBlockParameterCLM z) = z := by
  rw [balancedTwoBlockParameterCLM_apply]
  funext u
  cases u
  change z () / 2 - -(z () / 2) = z ()
  ring

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
  (π₀ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear m F.Carrier))
  (π₁ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier))

local notation "B₀" => Shahidi.twoBlocks m n hm hn
local notation "π" => Classification.twoBlockFactors hm hn π₀ π₁

private def balancedShahidiFactorsEquiv (z : ℂ) :
    letI := T.topology
    ∀ i, (twistedBlocks T B₀ π (balancedTwoBlockParameter z) i).representation.Equiv
      (T.shahidiTwistedPair z π₀.representation π₁.representation i) :=
  Fin.cases (Representation.Equiv.refl _) (Fin.cases (Representation.Equiv.refl _) finZeroElim)

/-- Equivalence of the values of the two presentations of the source induction. -/
def balancedShahidiSourceTensorEquiv (z : ℂ) :
    letI := T.topology
    BlockTensor T B₀ π ≃ₗ[ℂ] PiTensorProduct ℂ (Shahidi.pairCarrier π₀ π₁) :=
  PiTensorProduct.congr (fun i => (balancedShahidiFactorsEquiv T hm hn π₀ π₁ z i).toLinearEquiv)

set_option maxHeartbeats 800000 in
/-- The normalized source induction on the balanced line is equivalent to
Shahidi's source induction, using the same two twisted representations. -/
def balancedShahidiSourceEquiv (z : ℂ) :
    letI := T.topology
    (induced T B₀ π (balancedTwoBlockParameter z)).representation.Equiv
      (T.shahidiSource hm hn z π₀.representation π₁.representation) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (m + n)
  exact T.normalizedProductInducedEquiv B₀ (balancedShahidiFactorsEquiv T hm hn π₀ π₁ z)

set_option maxHeartbeats 800000 in
/-- Comparison of evaluations in the source induction. -/
theorem balancedShahidiSourceEquiv_eval (z : ℂ) :
    letI := T.topology
    ∀ (f : induced T B₀ π (balancedTwoBlockParameter z)) (g : GeneralLinear (m + n) F.Carrier),
      T.shahidiSourceEval hm hn z π₀.representation π₁.representation
          (balancedShahidiSourceEquiv T hm hn π₀ π₁ z f) g =
        balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z (inducedEval f g) := by
  intro f g
  rfl

/-- The permutation of the normalized two-block shape is Shahidi's target shape. -/
theorem permutedShape_twoBlocks_swap :
    permutedShape B₀ (Equiv.swap 0 1) = Shahidi.swappedTwoBlocks m n hm hn := by
  apply BlockShape.ext_of_size (B₁ := permutedShape B₀ (Equiv.swap 0 1))
    (B₂ := Shahidi.swappedTwoBlocks m n hm hn) rfl
  intro i
  fin_cases i <;> simp [permutedShape, BlockShape.permute, Shahidi.twoBlocks,
    Shahidi.swappedTwoBlocks]

private def inducedShapeEquiv {d : ℕ} {S Q : BlockShape d} (h : S = Q)
    {ρ : Blocks.{uF, uV} T S} {η : Blocks.{uF, uV} T Q}
    (hη : (h ▸ ρ : Blocks T Q) = η) {a : Fin S.length → ℂ} {b : Fin Q.length → ℂ}
    (hb : (h ▸ a : Fin Q.length → ℂ) = b) :
    letI := T.topology
    (induced T S ρ a).representation.Equiv (induced T Q η b).representation := by
  subst Q
  subst η
  subst b
  exact Representation.Equiv.refl _

private theorem inducedShapeEquiv_eval {d : ℕ} {S Q : BlockShape d} (h : S = Q)
    {ρ : Blocks.{uF, uV} T S} {η : Blocks.{uF, uV} T Q}
    (hη : (h ▸ ρ : Blocks T Q) = η) {a : Fin S.length → ℂ} {b : Fin Q.length → ℂ}
    (hb : (h ▸ a : Fin Q.length → ℂ) = b) :
    letI := T.topology
    ∀ (f : induced T S ρ a) (g : GeneralLinear d F.Carrier),
      inducedEval (inducedShapeEquiv T h hη hb f) g =
        blockTensorRankShapeEquiv Q rfl h hη (inducedEval f g) := by
  subst Q
  subst η
  subst b
  intros
  rfl

local notation "C" => Shahidi.swappedTwoBlocks m n hm hn
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

private def shahidiTargetBlocks : Blocks.{uF, uV} T C :=
  Fin.cases π₁ (Fin.cases π₀ finZeroElim)

private theorem shahidiTargetBlocks_eq :
    letI := T.topology
    (permutedShape_twoBlocks_swap hm hn ▸ permutedBlocks τ π : Blocks T C) =
      shahidiTargetBlocks T hm hn π₀ π₁ := by
  apply eq_of_heq
  have hCast {S Q : BlockShape (m + n)} (h : S = Q) (ρ : Blocks.{uF, uV} T S) :
      HEq (h ▸ ρ : Blocks T Q) ρ := by
    cases h
    rfl
  refine (hCast _ _).trans ?_
  apply Function.hfunext rfl
  intro i j hij
  cases hij
  fin_cases i <;> rfl

private theorem balancedShahidiTargetParameter_eq (z : ℂ) :
    (permutedShape_twoBlocks_swap hm hn ▸ permutedParameter (B := B₀) τ
      (balancedTwoBlockParameter z) : Fin (BlockShape.length C) → ℂ) =
        balancedTwoBlockParameter (-z) := by
  funext i
  rw [castBlockParameter_apply]
  fin_cases i <;> simp [permutedParameter, balancedTwoBlockParameter, neg_div]

private def balancedShahidiTargetFactorsEquiv (z : ℂ) :
    letI := T.topology
    ∀ i, (twistedBlocks T C (shahidiTargetBlocks T hm hn π₀ π₁)
          (balancedTwoBlockParameter (-z)) i).representation.Equiv
      (T.shahidiTwistedPair (-z) π₁.representation π₀.representation i) :=
  Fin.cases (Representation.Equiv.refl _) (Fin.cases (Representation.Equiv.refl _) finZeroElim)

/-- Equivalence of the values of the two presentations of the target induction. -/
def balancedShahidiTargetTensorEquiv (z : ℂ) :
    letI := T.topology
    BlockTensor T (permutedShape B₀ τ) (permutedBlocks τ π) ≃ₗ[ℂ]
      PiTensorProduct ℂ (Shahidi.pairCarrier π₁ π₀) :=
  (blockTensorRankShapeEquiv C rfl (permutedShape_twoBlocks_swap hm hn)
    (shahidiTargetBlocks_eq T hm hn π₀ π₁)).trans
      (PiTensorProduct.congr (fun i =>
        (balancedShahidiTargetFactorsEquiv T hm hn π₀ π₁ z i).toLinearEquiv))

set_option maxHeartbeats 1600000 in
/-- The swapped induction is equivalent to Shahidi's target, on the same ambient group. -/
def balancedShahidiTargetEquiv (z : ℂ) :
    letI := T.topology
    (induced T (permutedShape B₀ τ) (permutedBlocks τ π)
        (permutedParameter τ (balancedTwoBlockParameter z))).representation.Equiv
      (T.shahidiTarget hm hn z π₀.representation π₁.representation) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (m + n)
  let e := inducedShapeEquiv T (permutedShape_twoBlocks_swap hm hn)
    (shahidiTargetBlocks_eq T hm hn π₀ π₁) (balancedShahidiTargetParameter_eq hm hn z)
  let e' := T.normalizedProductInducedEquiv C (balancedShahidiTargetFactorsEquiv T hm hn π₀ π₁ z)
  exact e.trans e'

set_option maxHeartbeats 2200000 in
/-- Comparison of evaluations in the target induction. -/
theorem balancedShahidiTargetEquiv_eval (z : ℂ) :
    letI := T.topology
    ∀ (f : induced T (permutedShape B₀ τ) (permutedBlocks τ π)
        (permutedParameter τ (balancedTwoBlockParameter z))) (g : GeneralLinear (m + n) F.Carrier),
      T.shahidiTargetEval hm hn z π₀.representation π₁.representation
          (balancedShahidiTargetEquiv T hm hn π₀ π₁ z f) g =
        balancedShahidiTargetTensorEquiv T hm hn π₀ π₁ z (inducedEval f g) := by
  intro f g
  let θ := PiTensorProduct.congr (fun i =>
    (balancedShahidiTargetFactorsEquiv T hm hn π₀ π₁ z i).toLinearEquiv)
  exact congrArg θ (inducedShapeEquiv_eval T (permutedShape_twoBlocks_swap hm hn)
    (shahidiTargetBlocks_eq T hm hn π₀ π₁) (balancedShahidiTargetParameter_eq hm hn z) f g)

/-- The source coefficient equivalence sends a pure tensor to the ordered pair tensor. -/
theorem balancedShahidiSourceTensorEquiv_tprod (z : ℂ) :
    letI := T.topology
    ∀ v : (∀ i, π i),
      balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z (PiTensorProduct.tprod ℂ v) =
        Shahidi.pairTensor (v 0) (v 1) := by
  intro v
  let e := fun i => (balancedShahidiFactorsEquiv T hm hn π₀ π₁ z i).toLinearEquiv
  calc
    _ = PiTensorProduct.tprod ℂ (fun i => e i (v i)) := PiTensorProduct.congr_tprod e v
    _ = _ := by
      apply congrArg (fun w => PiTensorProduct.tprod ℂ w)
      funext i
      fin_cases i <;> rfl

private theorem balancedShahidiSourceTensorEquiv_apply_eq (z z₀ : ℂ) :
    letI := T.topology
    ∀ v : BlockTensor T B₀ π,
      balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z v =
        balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z₀ v := by
  let := T.topology
  let e := balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z
  let e₀ := balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z₀
  have he : e.toLinearMap = e₀.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    exact (balancedShahidiSourceTensorEquiv_tprod T hm hn π₀ π₁ z v).trans
      (balancedShahidiSourceTensorEquiv_tprod T hm hn π₀ π₁ z₀ v).symm
  intro v
  change e.toLinearMap v = e₀.toLinearMap v
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 1300000 in
/-- Transport of a flat section to Shahidi's source multiplies its values by
the determinant twist of the parabolic factor in the Iwasawa decomposition. -/
theorem balancedShahidiSourceEval_flat (z z₀ : ℂ) :
    letI := T.topology
    ∀ (f : induced T B₀ π (balancedTwoBlockParameter z₀)) (g : GeneralLinear (m + n) F.Carrier),
      T.shahidiSourceEval hm hn z π₀.representation π₁.representation
          (balancedShahidiSourceEquiv T hm hn π₀ π₁ z
            (extendParameterEquiv π (balancedTwoBlockParameter z₀) (balancedTwoBlockParameter z) f)) g =
        (iwasawaTwist T B₀ (fun i => balancedTwoBlockParameter z i -
          balancedTwoBlockParameter z₀ i) g : ℂ) •
          T.shahidiSourceEval hm hn z₀ π₀.representation π₁.representation
            (balancedShahidiSourceEquiv T hm hn π₀ π₁ z₀ f) g := by
  intro f g
  let s := balancedTwoBlockParameter z
  let s₀ := balancedTwoBlockParameter z₀
  let c : ℂ := iwasawaTwist T B₀ (fun i => s i - s₀ i) g
  let e := balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z
  calc
    _ = e (inducedEval (extendParameter f s) g) :=
      balancedShahidiSourceEquiv_eval T hm hn π₀ π₁ z (extendParameter f s) g
    _ = e (c • inducedEval f g) := congrArg e (inducedEval_extendParameter f s g)
    _ = c • e (inducedEval f g) := map_smul e _ _
    _ = _ := congrArg (fun w => c • w)
      ((balancedShahidiSourceTensorEquiv_apply_eq T hm hn π₀ π₁ z z₀ _).trans
        (balancedShahidiSourceEquiv_eval T hm hn π₀ π₁ z₀ f g).symm)

set_option maxHeartbeats 1400000 in
/-- The two evaluation maps identify tensor reindexing with the flip. -/
theorem balancedShahidiTargetTensorEquiv_reindex (z : ℂ) :
    letI := T.topology
    ∀ v : BlockTensor T B₀ π,
      balancedShahidiTargetTensorEquiv T hm hn π₀ π₁ z (tensorReindex π τ v) =
        Shahidi.pairFlip (balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z v) := by
  let := T.topology
  let M := (balancedShahidiTargetTensorEquiv T hm hn π₀ π₁ z).toLinearMap.comp
    (tensorReindex π τ).toLinearMap
  let N := Shahidi.pairFlip.toLinearMap.comp
    (balancedShahidiSourceTensorEquiv T hm hn π₀ π₁ z).toLinearMap
  have h : M = N := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    let e := fun i => (balancedShahidiTargetFactorsEquiv T hm hn π₀ π₁ z i).toLinearEquiv
    let U := blockTensorRankShapeEquiv C rfl (permutedShape_twoBlocks_swap hm hn)
      (shahidiTargetBlocks_eq T hm hn π₀ π₁)
    let v' : ∀ i, permutedBlocks τ π i := fun i => v (Equiv.symm τ i)
    let w : ∀ i, shahidiTargetBlocks T hm hn π₀ π₁ i :=
      Fin.cases (v 1) (Fin.cases (v 0) finZeroElim)
    have hw (i : Fin 2) : HEq (w i)
        (v (Equiv.symm τ (Fin.cast (congrArg BlockShape.length
          (permutedShape_twoBlocks_swap hm hn).symm) i))) := by
      fin_cases i <;> rfl
    have hr : tensorReindex π τ (PiTensorProduct.tprod ℂ v) =
        PiTensorProduct.tprod ℂ v' := PiTensorProduct.reindex_tprod (R := ℂ) τ v
    have hU : U (PiTensorProduct.tprod ℂ v') = PiTensorProduct.tprod ℂ w :=
      blockTensorRankShapeEquiv_tprod C rfl _ _ _ w hw
    calc
      _ = balancedShahidiTargetTensorEquiv T hm hn π₀ π₁ z (PiTensorProduct.tprod ℂ v') :=
        congrArg (balancedShahidiTargetTensorEquiv T hm hn π₀ π₁ z) hr
      _ = PiTensorProduct.congr e (PiTensorProduct.tprod ℂ w) :=
        congrArg (PiTensorProduct.congr e) hU
      _ = PiTensorProduct.tprod ℂ (fun i => e i (w i)) := PiTensorProduct.congr_tprod e w
      _ = Shahidi.pairTensor (V₁ := π₁) (V₂ := π₀) (v 1) (v 0) := by
        apply congrArg (fun a => PiTensorProduct.tprod ℂ a)
        funext i
        fin_cases i <;> rfl
      _ = _ := (Shahidi.pairFlip_pairTensor (V₁ := π₀) (V₂ := π₁) (v 0) (v 1)).symm.trans
        ((congrArg Shahidi.pairFlip (balancedShahidiSourceTensorEquiv_tprod T hm hn π₀ π₁ z v)).symm)
  exact DFunLike.congr_fun h

end Langlands.NormalizedIntertwining
