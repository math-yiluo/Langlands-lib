import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.RefinementStagesEvaluation
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.NormalizedIntertwining.WeylPairingCovariance

/-!
# Block-diagonal permutations and induction in stages

For a block shape `B`, a refinement `S` of its blocks and permutations `σ g` of the blocks of
every `S g`, the block-diagonal permutation of the flattened list `B.flatten S` permutes the
inner blocks of every outer block `g` by `σ g`. This module defines it, identifies the
permuted flattened shape, and writes the normalized induction of the flattened blocks at the
flattened parameter as the outer induction, at parameter `0`, of the inner inductions
`I(δ g, u g)`, with the evaluation formulas used for the intertwining integrals. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

section Combinatorics

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)

/-- Permute the inner blocks of every outer block by `σ i`, keeping the outer blocks in place. -/
def blockDiagonalPermutation (σ : ∀ i, Equiv.Perm (Fin (S i).length)) :
    Equiv.Perm (Fin (B.flatten S).length) :=
  (B.flattenBlockEquiv S).symm.trans
    ((Equiv.sigmaCongrRight σ).trans (B.flattenBlockEquiv S))

/-- The refinement `σ_i S_i` of the block-diagonally permuted list. -/
abbrev blockDiagonalRefinement (σ : ∀ i, Equiv.Perm (Fin (S i).length)) : BlockRefinement B :=
  fun i => permutedShape (S i) (σ i)

theorem blockDiagonalPermutation_apply (σ : ∀ i, Equiv.Perm (Fin (S i).length))
    (q : (i : Fin B.length) × Fin (S i).length) :
    blockDiagonalPermutation B S σ (B.flattenBlockEquiv S q) =
      B.flattenBlockEquiv S ⟨q.1, σ q.1 q.2⟩ := by
  simp [blockDiagonalPermutation]

theorem blockDiagonalPermutation_symm_apply (σ : ∀ i, Equiv.Perm (Fin (S i).length))
    (q : (i : Fin B.length) × Fin (S i).length) :
    (blockDiagonalPermutation B S σ)⁻¹ (B.flattenBlockEquiv S q) =
      B.flattenBlockEquiv S ⟨q.1, (σ q.1)⁻¹ q.2⟩ := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, blockDiagonalPermutation_apply]
  simp

/-- The flattened lists of the two refinements have the same length, by definition. -/
theorem flatten_blockDiagonalRefinement_length (σ : ∀ i, Equiv.Perm (Fin (S i).length)) :
    (B.flatten (blockDiagonalRefinement B S σ)).length = (B.flatten S).length := rfl

/-- Permuting the flattened list block-diagonally gives the flattened list of the
permuted inner shapes. -/
theorem permutedShape_flatten_blockDiagonal (σ : ∀ i, Equiv.Perm (Fin (S i).length)) :
    permutedShape (B.flatten S) (blockDiagonalPermutation B S σ) =
      B.flatten (blockDiagonalRefinement B S σ) := by
  refine BlockShape.ext_of_size rfl fun k => ?_
  obtain ⟨q, rfl⟩ := (B.flattenBlockEquiv S).surjective k
  change (B.flatten S).size ((blockDiagonalPermutation B S σ)⁻¹ (B.flattenBlockEquiv S q)) =
    (B.flatten (blockDiagonalRefinement B S σ)).size
      (B.flattenBlockEquiv (blockDiagonalRefinement B S σ) q)
  rw [blockDiagonalPermutation_symm_apply, B.flatten_size_flattenBlockEquiv]
  exact (B.flatten_size_flattenBlockEquiv (blockDiagonalRefinement B S σ) q).symm

end Combinatorics

section StagesEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g))

/-- The flattened parameter: `u g j` at the inner block `j` of `g`. -/
def flatParameter (u : ∀ g, Fin (S g).length → ℂ) : Fin (B.flatten S).length → ℂ :=
  fun k => u ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2

/-- Induction in stages at complex inner parameters: the outer normalized induction of the
inner inductions `I(δ g, u g)` is the induction of the flattened blocks at the flattened
parameter. -/
def blockStagesEquiv (u : ∀ g, Fin (S g).length → ℂ) :
    letI := T.topology
    (T.normalizedProductInduced B (fun g => (induced T (S g) (δ g) (u g)).representation)).Equiv
      (induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
        (flatParameter B S u)).representation :=
  Parabolic.flattenProductInduction T B S (fun g => twistedBlocks T (S g) (δ g) (u g))

end StagesEquiv

section CoarseStages

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g))

/-- The inner inductions `I(δ g, u g)` as blocks of the outer shape. -/
abbrev innerBlocks (u : ∀ g, Fin (S g).length → ℂ) : Blocks.{uF, max uF uV} T B :=
  fun g => induced T (S g) (δ g) (u g)

theorem twistedBlocks_zero_representation' {N' : ℕ} {D : BlockShape N'}
    (π : Blocks.{uF, uV} T D) (i : Fin D.length) :
    letI := T.topology
    (twistedBlocks T D π 0 i).representation = (π i).representation := by
  let := T.topology
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro w
  simp [twistedBlocks, Langlands.twist, T.determinantComplexPower_zero]
  rfl

/-- The identity of a block twisted by `|det|^0` with the block. -/
def zeroTwistEquiv {N' : ℕ} {D : BlockShape N'} (π : Blocks.{uF, uV} T D) (i : Fin D.length) :
    letI := T.topology
    (twistedBlocks T D π 0 i).representation.Equiv (π i).representation :=
  letI := T.topology
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => by
    rw [twistedBlocks_zero_representation' T π i]
    rfl

/-- Induction in stages with the outer induction written as `I(Y, 0)`, `Y g = I(δ g, u g)`. -/
def coarseStagesEquiv (u : ∀ g, Fin (S g).length → ℂ) :
    letI := T.topology
    (induced T B (innerBlocks T B S δ u) 0).representation.Equiv
      (induced T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
        (flatParameter B S u)).representation :=
  letI := T.topology
  (T.normalizedProductInducedEquiv B (zeroTwistEquiv T (innerBlocks T B S δ u))).trans
    (blockStagesEquiv T B S δ u)

set_option maxHeartbeats 1000000 in
/-- Evaluation in stages: evaluate the outer section, then every inner function at `1`, and
regroup the tensor coefficients. -/
theorem coarseStagesEquiv_eval (u : ∀ g, Fin (S g).length → ℂ)
    (F' : induced T B (innerBlocks T B S δ u) 0) (x : GeneralLinear N F.Carrier) :
    inducedEval (coarseStagesEquiv T B S δ u F') x =
      Parabolic.flattenInnerEvaluation T B S (fun g => twistedBlocks T (S g) (δ g) (u g)) 1
        (inducedEval F' x) := by
  let := T.topology
  have h := Parabolic.flattenProductInduction_eval T B S
    (fun g => twistedBlocks T (S g) (δ g) (u g))
    (T.normalizedProductInducedEquiv B (zeroTwistEquiv T (innerBlocks T B S δ u)) F') x
  refine h.trans (congrArg _ ?_)
  change PiTensorProduct.map (fun g => (LinearEquiv.refl ℂ
    (innerBlocks T B S δ u g : Type (max uF uV))).toLinearMap) (inducedEval F' x) =
    inducedEval F' x
  rw [show (fun g => (LinearEquiv.refl ℂ
    (innerBlocks T B S δ u g : Type (max uF uV))).toLinearMap) = fun g => LinearMap.id from rfl,
    PiTensorProduct.map_id]
  rfl

/-- Levi covariance at a Levi point whose blocks have determinant norm one. -/
theorem inducedEval_levi_mul_of_norm_one {N' : ℕ} {D : BlockShape N'}
    {π : Blocks.{uF, uV} T D} {s : Fin D.length → ℂ} (f : induced T D π s)
    (b : D.Levi F.Carrier) (hb : ∀ g, T.determinantNorm (D.size g) (b g) = 1)
    (x : GeneralLinear N' F.Carrier) :
    letI := T.topology
    let τ : Representation ℂ (D.Levi F.Carrier) (BlockTensor T D π) :=
      (leviTensor T D π s).representation
    inducedEval f (D.leviEmbedding F.Carrier b * x) = τ b (inducedEval f x) := by
  let := T.topology
  intro τ
  have hb' : T.leviHalfModulus D b = 1 :=
    (T.leviHalfModulus_eq_one D b).mpr
      (T.normOneLevi_le_ker_leviModulus D ((T.mem_normOneLevi D b).mpr hb))
  rw [inducedEval_levi_mul f b x, hb', Units.val_one, one_smul]

/-- Evaluation of an inner function at a point of its group. -/
def innerEvaluation (u : ∀ g, Fin (S g).length → ℂ) (g : Fin B.length)
    (h : GeneralLinear (B.size g) F.Carrier) :
    (innerBlocks T B S δ u g : Type (max uF uV)) →ₗ[ℂ] BlockTensor T (S g) (δ g) :=
  let := T.topology
  let := T.generalLinearTopologicalGroup (B.size g)
  Induction.FiniteProductTensorBijective.evalLinear ((S g).parabolic F.Carrier) _ h

/-- Evaluate the inner functions at the blocks of a Levi point and flatten their tensor. -/
def stagesTensorEvaluation (u : ∀ g, Fin (S g).length → ℂ) (m : B.Levi F.Carrier) :
    BlockTensor T B (innerBlocks T B S δ u) →ₗ[ℂ]
      BlockTensor T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ) :=
  (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))).toLinearMap.comp
    (PiTensorProduct.map (fun g => innerEvaluation T B S δ u g (m g)))

set_option backward.isDefEq.respectTransparency.types true in
theorem stagesTensorEvaluation_tprod (u : ∀ g, Fin (S g).length → ℂ) (m : B.Levi F.Carrier)
    (f : ∀ g, (innerBlocks T B S δ u g : Type (max uF uV))) :
    stagesTensorEvaluation T B S δ u m (PiTensorProduct.tprod ℂ f) =
      Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))
        (PiTensorProduct.tprod ℂ (fun g =>
          inducedEval (T := T) (B := S g) (π := δ g) (s := u g) (f g) (m g))) := by
  let e (g : Fin B.length) := innerEvaluation T B S δ u g (m g)
  exact congrArg (fun z => Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV)) z)
    (PiTensorProduct.map_tprod e f)

set_option backward.isDefEq.respectTransparency.types true in
theorem flattenInnerEvaluation_eq (u : ∀ g, Fin (S g).length → ℂ) (m : B.Levi F.Carrier) :
    Parabolic.flattenInnerEvaluation T B S (fun g => twistedBlocks T (S g) (δ g) (u g)) m =
      stagesTensorEvaluation T B S δ u m :=
  rfl

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1000000 in
/-- Evaluation in stages at a Levi point with blocks of determinant norm one: the inner
functions are evaluated at the blocks of the Levi point. -/
theorem coarseStages_eval_levi (u : ∀ g, Fin (S g).length → ℂ)
    (F' : induced T B (innerBlocks T B S δ u) 0) (b : B.Levi F.Carrier)
    (hb : ∀ g, T.determinantNorm (B.size g) (b g) = 1) (x : GeneralLinear N F.Carrier) :
    inducedEval (coarseStagesEquiv T B S δ u F') (B.leviEmbedding F.Carrier b * x) =
      stagesTensorEvaluation T B S δ u b (inducedEval F' x) := by
  let := T.topology
  rw [coarseStagesEquiv_eval, flattenInnerEvaluation_eq,
    inducedEval_levi_mul_of_norm_one T F' b hb x]
  generalize inducedEval F' x = v
  let ρ : BlockTensor T B (innerBlocks T B S δ u) →ₗ[ℂ] BlockTensor T B (innerBlocks T B S δ u) :=
    (leviTensor T B (innerBlocks T B S δ u) 0).representation b
  suffices h : (stagesTensorEvaluation T B S δ u 1).comp ρ = stagesTensorEvaluation T B S δ u b from
    LinearMap.congr_fun h v
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro w
  change stagesTensorEvaluation T B S δ u 1 (ρ (PiTensorProduct.tprod ℂ w)) =
    stagesTensorEvaluation T B S δ u b (PiTensorProduct.tprod ℂ w)
  have hρ : ρ (PiTensorProduct.tprod ℂ w) = PiTensorProduct.tprod ℂ
      (fun g => (innerBlocks T B S δ u g).representation (b g) (w g)) := by
    refine (FiniteTensor.external_tprod
      (fun g => (twistedBlocks T B (innerBlocks T B S δ u) 0 g).representation) b w).trans ?_
    congr 1
    funext g
    rw [twistedBlocks_zero_representation' T (innerBlocks T B S δ u) g]
    rfl
  rw [hρ, stagesTensorEvaluation_tprod, stagesTensorEvaluation_tprod]
  congr 2
  funext g
  change inducedEval (T := T) (B := S g) (π := δ g) (s := u g) (w g) (1 * b g) =
    inducedEval (T := T) (B := S g) (π := δ g) (s := u g) (w g) (b g)
  rw [one_mul]

end CoarseStages

end Langlands.NormalizedIntertwining
