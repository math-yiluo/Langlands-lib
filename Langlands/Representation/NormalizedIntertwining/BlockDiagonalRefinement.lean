import Langlands.Representation.NormalizedIntertwining.BlockDiagonalValue
import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport
import Langlands.Representation.NormalizedIntertwining.RefinementInducedEquiv
import Langlands.Representation.NormalizedIntertwining.SegmentCenterShift
import Langlands.Representation.Clifford.Classes

/-!
# Block-diagonal normalized operators on refined data
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

section YEquiv

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {n : ℕ} (D : BlockShape n)

theorem twist_determinantComplexPower_zero
    (ρ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) :
    letI := T.topology
    Langlands.twist (T.determinantComplexPower n 0) ρ.representation = ρ.representation := by
  let := T.topology
  rw [T.determinantComplexPower_zero]
  exact Langlands.Clifford.twist_one _

/-- The product induced from real exponents as the induced representation `I(δ, v)`. -/
def yEquiv (δ : Blocks.{uF, uV} T D) (v : Fin D.length → ℝ) :
    letI := T.topology
    (T.twistedProductInduced D δ v).representation.Equiv
      (induced T D δ (fun j => (v j : ℂ))).representation :=
  letI := T.topology
  (equivOfRepresentationEq (twist_determinantComplexPower_zero T
      (T.twistedProductInduced D δ v))).symm.trans
    ((shiftedBlockInducedEquiv T D δ v 0 (Iso.refl _)).trans
      (inducedCast T rfl HEq.rfl (heq_of_eq (funext fun j => zero_add (v j : ℂ)))))

theorem yEquiv_eval (δ : Blocks.{uF, uV} T D) (v : Fin D.length → ℝ)
    (a : T.twistedProductInduced D δ v) (g : GeneralLinear n F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    inducedEval (yEquiv T D δ v a) g =
      Induction.eval (D.parabolic F.Carrier) _ (SmoothRep.equivOfIso (Iso.refl _) a) g := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  change inducedEval (inducedCast T rfl HEq.rfl (heq_of_eq (funext fun j => zero_add (v j : ℂ)))
    (shiftedBlockInducedEquiv T D δ v 0 (Iso.refl _) a)) g = _
  rw [inducedCast_eval]
  change inducedEval (shiftedBlockInducedEquiv T D δ v 0 (Iso.refl _) a) g = _
  rw [shiftedBlockInducedEquiv_eval, T.determinantComplexPower_zero]
  exact one_smul ℂ _

end YEquiv

section CenterShift

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {n : ℕ} {D : BlockShape n} {ρ : Blocks.{uF, uV} T D} {σ : Equiv.Perm (Fin D.length)}

theorem determinantComplexPower_eq_one_of_mem_maximalCompact (c : ℂ)
    {g : GeneralLinear n F.Carrier} (hg : g ∈ maximalCompact T n) :
    T.determinantComplexPower n c g = 1 := by
  apply Units.ext
  rw [T.determinantComplexPower_apply, determinantNorm_eq_one_of_mem_integralSubgroup g hg]
  simp

/-- A common shift `c` of all parameters does not change the value of a presentation on
compact restrictions. -/
theorem compactRestriction_centerShift_value
    (Q : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ)) (c : ℂ)
    (s s' : Fin D.length → ℂ) (hs : ∀ j, s' j = s j + c)
    (f : induced T D ρ s) (f' : induced T D ρ s')
    (hf : compactRestriction f' = compactRestriction f) :
    compactRestriction ((Q.centerShift c).value s' f') = compactRestriction (Q.value s f) := by
  let := T.topology
  obtain rfl : s' = fun j => s j + c := funext hs
  have hf' : f' = inducedCenterShiftEquiv (π := ρ) s c f :=
    compactRestriction_injective _ (hf.trans (compactRestriction_centerShift s c f).symm)
  subst hf'
  rw [RationalFamily.centerShift_value]
  have he := centerShiftMap_apply (π := ρ) (π' := permutedBlocks σ ρ) c (Q.value s) f
  exact (congrArg (fun g => compactRestriction g) he).trans
    (compactRestriction_centerShift (permutedParameter σ s) c (Q.value s f))

end CenterShift

section Coarse

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (v : ∀ g, Fin (S g).length → ℝ) (t : Fin B.length → ℂ)

/-- The products induced from the real inner exponents, as blocks of the outer shape. -/
abbrev refinedBlocks : Blocks.{uF, max uF uV} T B :=
  fun g => T.twistedProductInduced (S g) (δ g) (v g)

/-- The inner parameters `t g + v g j`. -/
abbrev shiftedInner : ∀ g, Fin (S g).length → ℂ :=
  fun g j => t g + (v g j : ℂ)

/-- The common shift of the inner exponents of `g` by `t g`, on inner functions. -/
def innerShiftMap (g : Fin B.length) :
    (refinedBlocks T B S δ v g : Type (max uF uV)) →ₗ[ℂ]
      (innerBlocks T B S δ (shiftedInner B S v t) g : Type (max uF uV)) :=
  letI := T.topology
  (shiftedBlockInducedEquiv T (S g) (δ g) (v g) (t g) (Iso.refl _)).toLinearEquiv.toLinearMap

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4000000 in
/-- The refinement equivalence written in stages: the outer section of inner sections
corresponding to a section of `I(Y, t)` has, at every point, the value obtained by shifting
every inner function by `|det|^{t g}`. -/
theorem coarseStages_symm_refinementSource_eval (f : induced T B (refinedBlocks T B S δ v) t)
    (x : GeneralLinear N F.Carrier) :
    inducedEval ((coarseStagesEquiv T B S δ (shiftedInner B S v t)).symm
        (refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _) f)) x =
      PiTensorProduct.map (fun g => innerShiftMap T B S δ v t g) (inducedEval f x) := by
  let := T.topology
  let u := shiftedInner B S v t
  let G := (coarseStagesEquiv T B S δ u).symm
    (refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _) f)
  apply stagesTensor_eq_of_eval_eq T B S δ u
  intro m hm
  have hn (g : Fin B.length) : T.determinantNorm (B.size g) (m g) = 1 :=
    determinantNorm_eq_one_of_mem_integralSubgroup (T := T) (m g) (hm g)
  have h1 := coarseStages_eval_levi T B S δ u G m hn x
  rw [Representation.Equiv.apply_symm_apply] at h1
  change stagesTensorEvaluation T B S δ u m (inducedEval G x) = _
  rw [← h1]
  refine (refinementSourceEquiv_eval T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _) f
    (B.leviEmbedding F.Carrier m * x)).trans ?_
  rw [inducedEval_levi_mul_of_norm_one T f m hn x]
  generalize inducedEval f x = z
  let τ := (leviTensor T B (refinedBlocks T B S δ v) t).representation m
  suffices h : (refinementCoefficientEval T B S (refinedBlocks T B S δ v) δ v
      (fun _ => Iso.refl _)).comp τ =
      (stagesTensorEvaluation T B S δ u m).comp
        (PiTensorProduct.map (fun g => innerShiftMap T B S δ v t g)) from
    LinearMap.congr_fun h z
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro w
  change refinementCoefficientEval T B S (refinedBlocks T B S δ v) δ v (fun _ => Iso.refl _)
      (τ (PiTensorProduct.tprod ℂ w)) =
    stagesTensorEvaluation T B S δ u m
      (PiTensorProduct.map (fun g => innerShiftMap T B S δ v t g) (PiTensorProduct.tprod ℂ w))
  rw [PiTensorProduct.map_tprod, stagesTensorEvaluation_tprod]
  have hτ : τ (PiTensorProduct.tprod ℂ w) = PiTensorProduct.tprod ℂ
      (fun g => (twistedBlocks T B (refinedBlocks T B S δ v) t g).representation (m g) (w g)) :=
    FiniteTensor.external_tprod _ m w
  rw [hτ]
  change Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type uV))
      (PiTensorProduct.map (blockRefinementEval T B S (refinedBlocks T B S δ v) δ v
        (fun _ => Iso.refl _)) (PiTensorProduct.tprod ℂ _)) = _
  rw [PiTensorProduct.map_tprod]
  congr 2
  funext g
  have hdet := determinantComplexPower_eq_one_of_mem_maximalCompact (t g) (hm g)
  have hR : (twistedBlocks T B (refinedBlocks T B S δ v) t g).representation (m g) (w g) =
      (refinedBlocks T B S δ v g).representation (m g) (w g) := by
    show (Langlands.twist (T.determinantComplexPower (B.size g) (t g))
      (refinedBlocks T B S δ v g).representation) (m g) (w g) = _
    simp [Langlands.twist, hdet]
  rw [hR]
  change _ = inducedEval (shiftedBlockInducedEquiv T (S g) (δ g) (v g) (t g) (Iso.refl _) (w g)) (m g)
  rw [shiftedBlockInducedEquiv_eval, hdet, Units.val_one, one_smul]
  let := isTopologicalRing T
  let := T.generalLinearTopologicalGroup (B.size g)
  change Induction.eval ((S g).parabolic F.Carrier)
      ((S g).inducingRepresentation (T.leviHalfCharacter (S g))
        (FiniteTensor.externalFunctor.obj (T.twistedBlocks (S g) (δ g) (v g))).representation)
      (SmoothRep.equivOfIso (Iso.refl _) (w g)) (1 * m g) = _
  rw [one_mul]
  rfl

end Coarse

section Compact

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (v : ∀ g, Fin (S g).length → ℝ) (t : Fin B.length → ℂ)

/-- On compact restrictions the shift by `|det|^{t g}` agrees with the identification at the real
exponents. -/
theorem compactRestriction_innerShiftMap (g : Fin B.length)
    (a : (refinedBlocks T B S δ v g : Type (max uF uV))) :
    compactRestriction (innerShiftMap T B S δ v t g a) =
      compactRestriction (yEquiv T (S g) (δ g) (v g) a) := by
  let := T.topology
  funext k
  change inducedEval (shiftedBlockInducedEquiv T (S g) (δ g) (v g) (t g) (Iso.refl _) a) k.val =
    inducedEval (yEquiv T (S g) (δ g) (v g) a) k.val
  rw [shiftedBlockInducedEquiv_eval, yEquiv_eval,
    determinantComplexPower_eq_one_of_mem_maximalCompact (t g) k.property, Units.val_one, one_smul]

end Compact

section Local

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)

/-- The real inner exponents after the inner permutations. -/
abbrev permutedOffsets : ∀ g, Fin (blockDiagonalRefinement B S σ g).length → ℝ :=
  fun g i => v g ((σ g)⁻¹ i)

/-- The inner values at the real exponents, on the products induced from them. -/
def refinedLocalValue
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (g : Fin B.length) :
    letI := T.topology
    (refinedBlocks T B S δ v g).representation.IntertwiningMap
      (refinedBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) g).representation :=
  letI := T.topology
  (yEquiv T (permutedShape (S g) (σ g)) (permutedBlocks (σ g) (δ g))
      (permutedOffsets B S σ v g)).symm.toIntertwiningMap.comp
    (((Q g).value (fun j => (v g j : ℂ))).comp
      (yEquiv T (S g) (δ g) (v g)).toIntertwiningMap)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
/-- Induction in stages of the shifted inner values on the image of the refinement equivalence
is the refinement equivalence of the induced inner values at the real exponents. -/
theorem coarseStages_centerShift_refinedSource
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (t : Fin B.length → ℂ) (f : induced T B (refinedBlocks T B S δ v) t) :
    coarseStagesEquiv T B (blockDiagonalRefinement B S σ) (fun g => permutedBlocks (σ g) (δ g))
        (shiftedInner B (blockDiagonalRefinement B S σ) (permutedOffsets B S σ v) t)
        (inducedBlockMap (B := B) (π := innerBlocks T B S δ (shiftedInner B S v t))
          (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g))
            (shiftedInner B (blockDiagonalRefinement B S σ) (permutedOffsets B S σ v) t))
          (fun g => ((Q g).centerShift (t g)).value (shiftedInner B S v t g)) 0
          ((coarseStagesEquiv T B S δ (shiftedInner B S v t)).symm
            (refinementSourceEquiv T B S (refinedBlocks T B S δ v) δ v t (fun _ => Iso.refl _) f))) =
      refinementSourceEquiv T B (blockDiagonalRefinement B S σ)
        (refinedBlocks T B (blockDiagonalRefinement B S σ) (fun g => permutedBlocks (σ g) (δ g))
          (permutedOffsets B S σ v))
        (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t (fun _ => Iso.refl _)
        (inducedBlockMap (B := B) (π := refinedBlocks T B S δ v)
          (π' := refinedBlocks T B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
          (fun g => refinedLocalValue T B S δ σ v Q g) t f) := by
  let := T.topology
  let CS' := coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g))
    (shiftedInner B (blockDiagonalRefinement B S σ) (permutedOffsets B S σ v) t)
  refine (congrArg CS' (?_ : _ = CS'.symm _)).trans (Representation.Equiv.apply_symm_apply CS' _)
  apply induced_ext
  intro x
  rw [inducedEval_inducedBlockMap, coarseStages_symm_refinementSource_eval T B S δ v t f x,
    coarseStages_symm_refinementSource_eval T B (blockDiagonalRefinement B S σ)
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t _ x,
    inducedEval_inducedBlockMap]
  generalize inducedEval f x = z
  suffices h : ∀ g, (((Q g).centerShift (t g)).value (shiftedInner B S v t g)).toLinearMap ∘ₗ
      innerShiftMap T B S δ v t g =
      innerShiftMap T B (blockDiagonalRefinement B S σ) (fun g => permutedBlocks (σ g) (δ g))
        (permutedOffsets B S σ v) t g ∘ₗ (refinedLocalValue T B S δ σ v Q g).toLinearMap by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp, ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp]
    exact congrArg (fun M => PiTensorProduct.map M z) (funext h)
  intro g
  apply LinearMap.ext
  intro a
  apply compactRestriction_injective
  change compactRestriction (((Q g).centerShift (t g)).value (shiftedInner B S v t g)
      (innerShiftMap T B S δ v t g a)) =
    compactRestriction (innerShiftMap T B (blockDiagonalRefinement B S σ)
      (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t g
      (refinedLocalValue T B S δ σ v Q g a))
  rw [compactRestriction_innerShiftMap T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t g]
  have hA : yEquiv T (permutedShape (S g) (σ g)) (permutedBlocks (σ g) (δ g))
      (permutedOffsets B S σ v g) (refinedLocalValue T B S δ σ v Q g a) =
      (Q g).value (fun j => (v g j : ℂ)) (yEquiv T (S g) (δ g) (v g) a) :=
    Representation.Equiv.apply_symm_apply _ _
  rw [hA]
  exact compactRestriction_centerShift_value (Q g) (t g) (fun j => (v g j : ℂ))
    (shiftedInner B S v t g) (fun j => add_comm _ _) (yEquiv T (S g) (δ g) (v g) a)
    (innerShiftMap T B S δ v t g a) (compactRestriction_innerShiftMap T B S δ v t g a)

end Local

section Normalized

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (v : ∀ g, Fin (S g).length → ℝ)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The value of the normalized operator of a block-diagonal permutation on refined data: on the
image of the refinement equivalence it is induced, at the outer parameter, from the inner values
at the real exponents. -/
theorem blockDiagonal_value_refinedSource
    (hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (Q : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id (permutedParameter (σ g)))
    (hQ : ∀ g, IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q g))
    (hQv : ∀ g, (Q g).IsRegularAt (fun j => (v g j : ℂ)))
    (P : RationalFamily (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (permutedBlocks (blockDiagonalPermutation B S σ)
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ))
      id (permutedParameter (blockDiagonalPermutation B S σ)))
    (hP : IsNormalizedPresentation F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) P)
    (t : Fin B.length → ℂ) (hPt : P.IsRegularAt (flatParameter B S (shiftedInner B S v t)))
    (f : induced F.canonicalTopologicalData B (refinedBlocks F.canonicalTopologicalData B S δ v) t) :
    P.value (flatParameter B S (shiftedInner B S v t))
        (refinementSourceEquiv F.canonicalTopologicalData B S
          (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t (fun _ => Iso.refl _) f) =
      blockDiagonalTargetCast F.canonicalTopologicalData B S δ σ (shiftedInner B S v t)
        (refinementSourceEquiv F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
          (refinedBlocks F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
            (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
          (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v) t (fun _ => Iso.refl _)
          (inducedBlockMap (B := B) (π := refinedBlocks F.canonicalTopologicalData B S δ v)
            (π' := refinedBlocks F.canonicalTopologicalData B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (permutedOffsets B S σ v))
            (fun g => refinedLocalValue F.canonicalTopologicalData B S δ σ v Q g) t f)) := by
  let := F.canonicalTopologicalData.topology
  let u := shiftedInner B S v t
  let Q' (g : Fin B.length) := (Q g).centerShift (t g)
  have hQ' (g : Fin B.length) : IsNormalizedPresentation F ψ ν (σ g) (δ g) (Q' g) :=
    (hQ g).centerShift (t g)
  have hQ'u (g : Fin B.length) : (Q' g).IsRegularAt (u g) := by
    change (Q' g).denAt (u g) ≠ 0
    rw [RationalFamily.centerShift_denAt]
    have h : (Q g).denAt (fun j => u g j - t g) = (Q g).denAt (fun j => (v g j : ℂ)) := by
      congr 1
      funext j
      change t g + (v g j : ℂ) - t g = _
      ring
    exact h ▸ hQv g
  have h1 := blockDiagonal_normalized_value_flat ψ ν B S δ σ hδ Q' hQ' P hP u hPt hQ'u
    ((coarseStagesEquiv F.canonicalTopologicalData B S δ u).symm
      (refinementSourceEquiv F.canonicalTopologicalData B S
        (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t (fun _ => Iso.refl _) f))
  have h2 := Representation.Equiv.apply_symm_apply
    (coarseStagesEquiv F.canonicalTopologicalData B S δ u)
    (refinementSourceEquiv F.canonicalTopologicalData B S
      (refinedBlocks F.canonicalTopologicalData B S δ v) δ v t (fun _ => Iso.refl _) f)
  refine (congrArg (P.value (flatParameter B S u)) h2.symm).trans
    (h1.trans (congrArg (blockDiagonalTargetCast F.canonicalTopologicalData B S δ σ u) ?_))
  exact coarseStages_centerShift_refinedSource F.canonicalTopologicalData B S δ σ v Q t f

end Normalized

end Langlands.NormalizedIntertwining
