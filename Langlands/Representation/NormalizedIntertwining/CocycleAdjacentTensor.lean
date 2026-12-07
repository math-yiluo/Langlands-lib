import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentProjection
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof
import Langlands.Representation.Parabolic.OrderedRefinementTensorInduction

/-! # Evaluation in the adjacent tensor model -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric Parabolic

universe uF uV

private abbrev refinedBlockEvalLinear
    {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
    {N : ℕ} (D : BlockShape N) (R : BlockRefinement D)
    (A : RefinedInductionTensor.Factors.{uF, uV} F T D R)
    (a : Fin D.length) (l : GeneralLinear (D.size a) F.Carrier) :=
  letI := T.topology
  Induction.FiniteProductTensorBijective.evalLinear ((R a).parabolic F.Carrier)
    (twist (T.parabolicHalfModulus (R a))
      ((A a).representation.comp ((R a).leviProjection F.Carrier))) l

private theorem refined_eval_tensor
    {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
    {N : ℕ} (D : BlockShape N) (R : BlockRefinement D)
    (A : RefinedInductionTensor.Factors.{uF, uV} F T D R)
    (E : (RefinedInductionTensor.refinedRepresentation F T D R A).Equiv
      (RefinedInductionTensor.externalRepresentation F T D R A))
    (hE : RefinedInductionTensor.CanonicalInverse F T D R A E) :
    letI := T.topology
    ∀ (y : RefinedInductionTensor.RefinedFunctions F T D R A) (l : D.Levi F.Carrier),
      Induction.eval _ _ y l =
        PiTensorProduct.map (fun a => refinedBlockEvalLinear T D R A a (l a)) (E y) := by
  let := T.topology
  intro y l
  let L := PiTensorProduct.map (fun a => refinedBlockEvalLinear T D R A a (l a))
  let ev := Induction.FiniteProductTensorBijective.evalLinear
    (refinedParabolic F.Carrier D R)
    (twist (T.refinedParabolicHalfModulus D R)
      ((RefinedInductionTensor.inducingRepresentation F T D R A).comp
        (refinedLeviProjection F.Carrier D R))) l
  have hl : ev.comp E.symm.toLinearEquiv.toLinearMap = L := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change Induction.eval _ _ (E.symm (PiTensorProduct.tprod ℂ x)) l =
      PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x)
    rw [PiTensorProduct.map_tprod]
    exact hE x l
  change ev y = L (E y)
  have he := DFunLike.congr_fun hl (E y)
  change ev (E.symm (E y)) = L (E y) at he
  rw [E.symm_apply_apply] at he
  exact he

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} (B : BlockShape N) (k : ℕ) (hk : k + 1 < B.length)

local notation "C" => B.adjacentMerge k hk
local notation "S" => B.adjacentRefinement k hk
local notation "e" => B.adjacentBlockEquiv k hk
local notation "hs" => B.adjacentBlock_size k hk

variable (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)

/-- The inducing tensors for the inner inductions in the merged Levi. -/
abbrev adjacentTensorFactors :=
  orderedRefinementTensorFactors F T B C S e hs (twistedBlocks T B π s)

/-- The outer induction of the tensor product of the actual inner inductions. -/
def adjacentTensorStagesEquiv :=
  orderedRefinementTensorInductionEquiv F T B C S e hs (B.adjacent_index k hk)
    (twistedBlocks T B π s)

/-- The value of the outer induced section at an ambient group element. -/
def adjacentTensorStagesEval (f : induced T B π s) (g : GeneralLinear N F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  Induction.eval _ _ (adjacentTensorStagesEquiv B k hk π s f) g

/-- The regrouping of the original inducing tensor with its rank transports. -/
abbrev adjacentTensorRegroup :=
  FiniteTensor.glRefinementEquiv F T B C S e hs (twistedBlocks T B π s)

/-- Evaluation in one inner factor, as a linear map. -/
abbrev adjacentBlockEvalLinear (a : Fin (C).length)
    (l : GeneralLinear ((C).size a) F.Carrier) :=
  refinedBlockEvalLinear T C S (adjacentTensorFactors B k hk π s) a l

/-- Evaluate a single inner section in the adjacent refinement. -/
abbrev adjacentBlockEval (a : Fin (C).length)
    (x : RefinedInductionTensor.BlockFunctions F T C S
        (adjacentTensorFactors B k hk π s) a)
    (l : GeneralLinear ((C).size a) F.Carrier) :=
  adjacentBlockEvalLinear B k hk π s a l x

set_option maxHeartbeats 4200000 in
/-- The value of the inner section is obtained by tensoring the evaluation
maps at the components of the inner Levi point. -/
theorem adjacentTensorStages_inner_eval_map :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    letI := T.leviTopologicalGroup C
    ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier)
      (l : (C).Levi F.Carrier),
      adjacentTensorRegroup B k hk π s
          ((T.leviHalfModulus C l : ℂ)⁻¹ •
            inducedEval (T := T) (B := B) (π := π) (s := s) f
              ((C).leviEmbedding F.Carrier l * g)) =
        PiTensorProduct.map (fun a => adjacentBlockEvalLinear B k hk π s a (l a))
          (adjacentTensorStagesEval B k hk π s f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := T.leviTopologicalGroup C
  intro f g l
  let A := adjacentTensorFactors B k hk π s
  let E₀ := adjacentTensorRegroup B k hk π s
  let E₁ : Representation.Equiv
      (T.normalizedRefinedInduced C S
        ((leviTensor T B π s).representation.comp
          (B.leviRefinementEquiv C S e hs F.Carrier).symm.toMonoidHom))
      (RefinedInductionTensor.refinedRepresentation F T C S A) :=
    Induction.smoothInducedEquiv (refinedParabolic F.Carrier C S)
      (twistEquiv (T.refinedParabolicHalfModulus C S)
        (Representation.Equiv.mk E₀.toLinearEquiv
          (fun q => E₀.isIntertwining' (refinedLeviProjection F.Carrier C S q))))
  let comparison := (refinedInductionTensor.{uF, uV} p F T N C S A).some
  let inner := Induction.eval _ _ ((adjacentInductionEquiv B k hk π s).symm f) g
  have he := adjacentInductionEquiv_symm_eval B k hk π s f g l
  refine (congrArg (fun v => E₀ v) he).symm.trans ?_
  change Induction.eval _ _ (E₁ inner) l =
    PiTensorProduct.map (fun a => adjacentBlockEvalLinear B k hk π s a (l a))
      (comparison.val (E₁ inner))
  exact refined_eval_tensor T C S A comparison.val comparison.property (E₁ inner) l

/-- On a pure tensor, the inner evaluation applies each evaluation map to
the corresponding factor. -/
theorem adjacentTensorStages_inner_eval :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    letI := T.leviTopologicalGroup C
    ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier)
      (x : ∀ a, RefinedInductionTensor.BlockFunctions F T C S
        (adjacentTensorFactors B k hk π s) a)
      (l : (C).Levi F.Carrier),
      adjacentTensorStagesEval B k hk π s f g =
        PiTensorProduct.tprod ℂ x →
      adjacentTensorRegroup B k hk π s
          ((T.leviHalfModulus C l : ℂ)⁻¹ •
            inducedEval (T := T) (B := B) (π := π) (s := s) f
              ((C).leviEmbedding F.Carrier l * g)) =
        PiTensorProduct.tprod ℂ (fun a => adjacentBlockEval B k hk π s a (x a) (l a)) := by
  intro f g x l hx
  rw [adjacentTensorStages_inner_eval_map B k hk π s f g l, hx, PiTensorProduct.map_tprod]

section AdjacentPoint

variable {i j : Fin B.length} (hij : i.val + 1 = j.val)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "R" => B.adjacentRefinement i.val bound

set_option maxHeartbeats 4200000 in
/-- The outer half-modulus disappears at the adjacent inversion points. -/
theorem adjacentTensorStages_eval_inversionPoint_map :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ (f : induced T B π s) (g : GeneralLinear N F.Carrier)
      (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier),
      adjacentTensorRegroup B i.val bound π s
          (inducedEval (T := T) (B := B) (π := π) (s := s) f
            ((weylRepresentative B (Equiv.swap i j))⁻¹ *
              adjacentRectangleRadical B hij Y * g)) =
        PiTensorProduct.map
          (fun a => adjacentBlockEvalLinear B i.val bound π s a
            (adjacentInversionLeviPoint B hij Y a))
          (adjacentTensorStagesEval B i.val bound π s f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro f g Y
  let l := adjacentInversionLeviPoint B hij Y
  let v (u : GeneralLinear N F.Carrier) :=
    inducedEval (T := T) (B := B) (π := π) (s := s) f (u * g)
  let value := v ((D).leviEmbedding F.Carrier l)
  have hm := leviHalfModulus_adjacentInversionLeviPoint (T := T) B hij Y
  have hscale : (T.leviHalfModulus D l : ℂ)⁻¹ = 1 :=
    (congrArg (fun c : ℂˣ => (c : ℂ)⁻¹) hm).trans inv_one
  have hval := (congrArg (fun c : ℂ => c • value) hscale).trans (one_smul ℂ value)
  have hpoint := congrArg v (leviEmbedding_adjacentInversionLeviPoint B hij Y)
  have h := adjacentTensorStages_inner_eval_map B i.val bound π s f g l
  exact (congrArg (fun u => adjacentTensorRegroup B i.val bound π s u)
    (hval.trans hpoint)).symm.trans h

end AdjacentPoint

section MergedShape

variable {i j : Fin B.length} (hij : i.val + 1 = j.val)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "S₀" => B.adjacentRefinement i.val bound m
local notation "S₁" => B.adjacentSwapRefinement i.val bound m
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)

/-- In the merged slot the consecutive original blocks are the standard
two-block shape, transported along the equality of total ranks. -/
theorem adjacentRefinement_merged_eq_rankCast :
    (Q).rankCast (adjacentMergedRank B hij).symm = S₀ := by
  have hl : (Q).length = (S₀).length :=
    (B.adjacentRefinement_length_merged i.val bound).symm
  refine BlockShape.ext_of_size hl ?_
  intro a
  change (Q).size a = (S₀).size (Fin.cast hl a)
  rw [B.adjacentRefinement_size_merged]
  fin_cases a
  · exact congrArg B.size (Fin.ext rfl)
  · exact congrArg B.size (Fin.ext hij.symm)

/-- The merged slot of the swapped refinement is the same rank transport
of the opposite two-block shape. -/
theorem adjacentSwapRefinement_merged_eq_rankCast :
    (permutedShape (Q) (Equiv.swap (0 : Fin 2) 1)).rankCast
        (adjacentMergedRank B hij).symm = S₁ := by
  have hl : (permutedShape (Q) (Equiv.swap (0 : Fin 2) 1)).length = (S₁).length :=
    (B.adjacentRefinement_length_merged i.val bound).symm
  refine BlockShape.ext_of_size hl ?_
  intro a
  change (permutedShape (Q) (Equiv.swap (0 : Fin 2) 1)).size a =
    (S₁).size (Fin.cast hl a)
  rw [B.adjacentSwapRefinement_size_merged]
  fin_cases a
  · change B.size j = B.size _
    exact congrArg B.size (Fin.ext hij.symm)
  · change B.size i = B.size _
    exact congrArg B.size (Fin.ext (Nat.add_sub_cancel i.val 1).symm)

end MergedShape

end Langlands.NormalizedIntertwining
