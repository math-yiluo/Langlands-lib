import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.Induction.NormalizedProductCharacterTwist
import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.NormalizedIntertwining.RefinementStagesEvaluation

/-! # The source equivalence for refinement of normalized induction -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (B : BlockShape N)

private theorem consecutiveDeterminantTwist_eq (δ : Blocks.{uF, uV} T B)
    (v : Fin B.length → ℝ) (s : ℂ) (j : Fin B.length) :
    letI := T.topology
    twist (T.determinantComplexPower (B.size j) s)
        (T.twistedBlocks B δ v j).representation =
      (twistedBlocks T B δ (fun k => s + (v k : ℂ)) j).representation := by
  let := T.topology
  change twist (T.determinantComplexPower (B.size j) s)
    (twist (T.determinantPowerCharacter (B.size j) (v j)) (δ j).representation) =
      twist (T.determinantComplexPower (B.size j) (s + (v j : ℂ))) (δ j).representation
  rw [twist_twist, T.determinantComplexPower_add, T.determinantComplexPower_ofReal]

/-- Twist an isomorphism with a normalized product by the common ambient
determinant character. Each inner exponent is shifted by the same complex number. -/
def shiftedBlockInducedEquiv
    (δ : Blocks.{uF, uV} T B) (v : Fin B.length → ℝ) (s : ℂ) :
    letI := T.topology
    ∀ {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)},
      (A ≅ T.twistedProductInduced B δ v) →
        (twist (T.determinantComplexPower N s) A.representation).Equiv
          (induced T B δ (fun j => s + (v j : ℂ))).representation := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  intro A e
  let z := LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos s
  let χ : Induction.SmoothCharacter ℂ F.Carrierˣ :=
    ⟨T.unramifiedCharacter z, T.isOpen_ker_unramifiedCharacter z⟩
  exact (twistEquiv (T.determinantComplexPower N s) (SmoothRep.equivOfIso e)).trans
    ((T.normalizedProductDeterminantTwistEquiv B χ
      (fun j => (T.twistedBlocks B δ v j).representation)).trans
        (T.normalizedProductInducedEquiv B (fun j =>
          equivOfRepresentationEq (consecutiveDeterminantTwist_eq T B δ v s j))))

/-- On inner functions the shift multiplies the given isomorphism by the
common determinant character at the evaluation point. -/
theorem shiftedBlockInducedEquiv_eval
    (δ : Blocks.{uF, uV} T B) (v : Fin B.length → ℝ) (s : ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
      (e : A ≅ T.twistedProductInduced B δ v) (a : A) (g : GeneralLinear N F.Carrier),
      inducedEval (π := δ) (s := fun j => s + (v j : ℂ))
          (shiftedBlockInducedEquiv T B δ v s e a) g =
        (T.determinantComplexPower N s g : ℂ) •
          Induction.eval (B.parabolic F.Carrier) _ (SmoothRep.equivOfIso e a) g := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro A e a g
  have hmap : (FiniteTensor.externalMap (fun j =>
      (equivOfRepresentationEq
        (consecutiveDeterminantTwist_eq T B δ v s j)).toIntertwiningMap)).toLinearMap =
      LinearMap.id (R := ℂ) (M := BlockTensor T B δ) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change (FiniteTensor.externalMap (fun j => (equivOfRepresentationEq
      (consecutiveDeterminantTwist_eq T B δ v s j)).toIntertwiningMap))
      (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ x
    exact FiniteTensor.externalMap_tprod _ _
  change (FiniteTensor.externalMap (fun j => (equivOfRepresentationEq
      (consecutiveDeterminantTwist_eq T B δ v s j)).toIntertwiningMap)).toLinearMap _ = _
  rw [hmap]
  rfl

variable (S : BlockRefinement B)

/-- Applying one outer parameter to each inner factor adds that parameter to its
real exponent. Listing the resulting factors consecutively agrees with twisting
the flattened list directly. -/
theorem flattenedShiftedBlocks_eq
    (δ : ∀ i, Blocks.{uF, uV} T (S i)) (v : ∀ i, Fin (S i).length → ℝ)
    (s : Fin B.length → ℂ) :
    Parabolic.flattenedSmoothFamily F T B S
        (fun i => twistedBlocks T (S i) (δ i) (fun j => s i + (v i j : ℂ))) =
      twistedBlocks T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
        (fun k => let ij := (B.flattenBlockEquiv S).symm k; s ij.1 + (v ij.1 ij.2 : ℂ)) :=
  rfl

/-- Apply the shifted block equivalences to the values of the outer sections. -/
def coarseShiftedInducedEquiv
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (s : Fin B.length → ℂ) :
    letI := T.topology
    (∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) →
      (induced T B π s).representation.Equiv
        (T.normalizedProductInduced B (fun i =>
          T.normalizedProductInduced (S i)
            (fun j => (twistedBlocks T (S i) (δ i) (fun k => s i + (v i k : ℂ)) j).representation))) := by
  letI := T.topology
  intro e
  let eB (i : Fin B.length) :
      (twistedBlocks T B π s i).representation.Equiv
        (induced T (S i) (δ i) (fun j => s i + (v i j : ℂ))).representation :=
    shiftedBlockInducedEquiv T (S i) (δ i) (v i) (s i) (e i)
  exact T.normalizedProductInducedEquiv B eB

/-- Refine the twisted source induction by combining the shifted block isomorphisms
with induction in stages for the consecutive flattened list. -/
def refinementSourceEquiv
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (s : Fin B.length → ℂ) :
    letI := T.topology
    (∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) →
      (induced T B π s).representation.Equiv
        (induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
          (fun k =>
            let ij := (B.flattenBlockEquiv S).symm k
            s ij.1 + (v ij.1 ij.2 : ℂ))).representation :=
  letI := T.topology
  fun e => (coarseShiftedInducedEquiv T B S π δ v s e).trans
    (Parabolic.flattenProductInduction T B S (fun i =>
      twistedBlocks T (S i) (δ i) (fun j => s i + (v i j : ℂ))))

/-- Evaluate the identified inner induced representation at the identity. -/
def blockRefinementEval
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) :
    letI := T.topology
    (∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) →
    ∀ i, (π i : Type (max uF uV)) →ₗ[ℂ] BlockTensor T (S i) (δ i) :=
  letI := T.topology
  fun e i =>
    letI := T.generalLinearTopologicalGroup (B.size i)
    (Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
      (twist (T.parabolicHalfModulus (S i))
        (((S i).blockTensor (fun j => (T.twistedBlocks (S i) (δ i) (v i) j).representation)).comp
          ((S i).leviProjection F.Carrier))) 1).comp
      (SmoothRep.equivOfIso (e i)).toLinearEquiv.toLinearMap

/-- The parameter-independent map on values of the outer induced functions. -/
def refinementCoefficientEval
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) :
    letI := T.topology
    (∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) →
      BlockTensor T B π →ₗ[ℂ] BlockTensor T (B.flatten S)
        (Parabolic.flattenedSmoothFamily F T B S δ) :=
  letI := T.topology
  fun e => (Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type uV))).toLinearMap.comp
    (PiTensorProduct.map (blockRefinementEval T B S π δ v e))

set_option maxHeartbeats 1000000 in
/-- At any outer evaluation point the refinement equivalence applies the same
linear map to the section value, independently of the unramified parameters. -/
theorem refinementSourceEquiv_eval
    (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
    (v : ∀ i, Fin (S i).length → ℝ) (s : Fin B.length → ℂ) :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (f : induced T B π s) (g : GeneralLinear N F.Carrier),
      inducedEval (π := Parabolic.flattenedSmoothFamily F T B S δ)
          (s := fun k =>
            let ij := (B.flattenBlockEquiv S).symm k
            s ij.1 + (v ij.1 ij.2 : ℂ))
          (refinementSourceEquiv T B S π δ v s e f) g =
        refinementCoefficientEval T B S π δ v e (inducedEval f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro e f g
  let C := fun i => twistedBlocks T (S i) (δ i) (fun j => s i + (v i j : ℂ))
  let E := coarseShiftedInducedEquiv T B S π δ v s e
  refine (Parabolic.flattenProductInduction_eval T B S C (E f) g).trans ?_
  let eB := fun i => shiftedBlockInducedEquiv T (S i) (δ i) (v i) (s i) (e i)
  let M := (FiniteTensor.externalMap (fun i => (eB i).toIntertwiningMap)).toLinearMap
  change Parabolic.flattenInnerEvaluation T B S C 1 (M (inducedEval f g)) = _
  suffices h : (Parabolic.flattenInnerEvaluation T B S C 1).comp M =
      refinementCoefficientEval T B S π δ v e by
    exact LinearMap.congr_fun h (inducedEval f g)
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change Parabolic.flattenInnerEvaluation T B S C 1 (M (PiTensorProduct.tprod ℂ x)) =
    refinementCoefficientEval T B S π δ v e (PiTensorProduct.tprod ℂ x)
  have hM : M (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun i => eB i (x i)) := FiniteTensor.externalMap_tprod _ _
  rw [hM]
  let eEval (i : Fin B.length) :=
    letI := T.generalLinearTopologicalGroup (B.size i)
    Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
      (twist (T.parabolicHalfModulus (S i))
        (((S i).blockTensor (fun j => (C i j).representation)).comp
          ((S i).leviProjection F.Carrier))) 1
  let R := Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type uV))
  have hEval : (fun i => eEval i (eB i (x i))) =
      (fun i => blockRefinementEval T B S π δ v e i (x i)) := by
    funext i
    have h := shiftedBlockInducedEquiv_eval T (S i) (δ i) (v i) (s i) (e i) (x i) 1
    rw [map_one, Units.val_one, one_smul] at h
    exact h
  change R (PiTensorProduct.map eEval (PiTensorProduct.tprod ℂ (fun i => eB i (x i)))) =
    R (PiTensorProduct.map (blockRefinementEval T B S π δ v e) (PiTensorProduct.tprod ℂ x))
  rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
  exact congrArg (fun y => R (PiTensorProduct.tprod ℂ y)) hEval

end Langlands.NormalizedIntertwining
