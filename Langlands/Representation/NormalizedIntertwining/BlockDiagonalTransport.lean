import Langlands.Representation.NormalizedIntertwining.BlockDiagonalIntegral
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-!
# The target of a block-diagonal permutation in stages

The permuted flattened datum is the flattened datum of the permuted inner data, up to
equality of block shapes. Through this identification, the intertwining integral of a
block-diagonal permutation on sections induced in stages is induced in stages from the inner
intertwining integrals. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

section ShapeCast

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ}

/-- Tensor coefficients along an equality of block shapes. -/
def blockTensorCast {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ) :
    BlockTensor T B ρ ≃ₗ[ℂ] BlockTensor T D τ := by
  subst D
  have hρ' := eq_of_heq hρ
  subst τ
  exact LinearEquiv.refl ℂ _

theorem blockTensorCast_tprod {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    (v : ∀ i, (ρ i : Type uV)) (z : ∀ j, (τ j : Type uV))
    (hv : ∀ i j, i.val = j.val → HEq (v i) (z j)) :
    blockTensorCast T h hρ (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ z := by
  subst D
  have hρ' := eq_of_heq hρ
  subst τ
  have hz : v = z := funext fun i => eq_of_heq (hv i i rfl)
  subst z
  rfl

/-- Induced representations along an equality of block shapes. -/
def inducedCast {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t) :
    letI := T.topology
    (induced T B ρ s).representation.Equiv (induced T D τ t).representation := by
  let := T.topology
  subst D
  have hρ' := eq_of_heq hρ
  have hst' := eq_of_heq hst
  subst τ t
  exact Representation.Equiv.refl _

theorem inducedCast_eval {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ : Blocks.{uF, uV} T D} (hρ : HEq ρ τ)
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t)
    (f : induced T B ρ s) (g : GeneralLinear N F.Carrier) :
    inducedEval (inducedCast T h hρ hst f) g = blockTensorCast T h hρ (inducedEval f g) := by
  let := T.topology
  subst D
  have hρ' := eq_of_heq hρ
  have hst' := eq_of_heq hst
  subst τ t
  rfl

theorem blocks_heq_of_cast {B D : BlockShape N} (h : B = D)
    (ρ : Blocks.{uF, uV} T B) (τ : Blocks.{uF, uV} T D)
    (hρ : ∀ i, HEq (ρ i) (τ (Fin.cast (congrArg BlockShape.length h) i))) : HEq ρ τ := by
  subst D
  exact heq_of_eq (funext fun i => eq_of_heq (hρ i))

theorem params_heq_of_cast {B D : BlockShape N} (h : B = D)
    (s : Fin B.length → ℂ) (t : Fin D.length → ℂ)
    (hs : ∀ i, s i = t (Fin.cast (congrArg BlockShape.length h) i)) : HEq s t := by
  subst D
  exact heq_of_eq (funext hs)

end ShapeCast

section Target

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "e" => B.flattenBlockEquiv S
local notation "w" => blockDiagonalPermutation B S σ
local notation "S'" => blockDiagonalRefinement B S σ

theorem blockDiagonal_target_shape :
    B.flatten (blockDiagonalRefinement B S σ) = permutedShape (B.flatten S) w :=
  (permutedShape_flatten_blockDiagonal B S σ).symm

private theorem symm_target_index (q : (g : Fin B.length) × Fin (S g).length) :
    (B.flattenBlockEquiv S).symm (w⁻¹ (e q)) = ⟨q.1, (σ q.1)⁻¹ q.2⟩ := by
  rw [blockDiagonalPermutation_symm_apply, Equiv.symm_apply_apply]

theorem blockDiagonal_target_blocks_heq :
    HEq (Parabolic.flattenedSmoothFamily F T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)))
      (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ)) := by
  refine blocks_heq_of_cast T (blockDiagonal_target_shape B S σ) _ _ fun k => ?_
  obtain ⟨q, rfl⟩ := (B.flattenBlockEquiv S).surjective k
  have key1 : ∀ q q' : (g : Fin B.length) × Fin (S g).length, q = q' →
      HEq (δ q.1 ((σ q.1)⁻¹ q.2)) (δ q'.1 ((σ q'.1)⁻¹ q'.2)) := by
    rintro q _ rfl
    rfl
  have key2 : ∀ q q' : (g : Fin B.length) × Fin (S g).length, q = q' →
      HEq (δ q.1 q.2) (δ q'.1 q'.2) := by
    rintro q _ rfl
    rfl
  have h1 := key1 ((B.flattenBlockEquiv (blockDiagonalRefinement B S σ)).symm (e q)) q
    (Equiv.symm_apply_apply (B.flattenBlockEquiv (blockDiagonalRefinement B S σ)) q)
  have h2 := key2 ((B.flattenBlockEquiv S).symm (w⁻¹ (e q))) ⟨q.1, (σ q.1)⁻¹ q.2⟩
    (symm_target_index B S σ q)
  exact h1.trans h2.symm

theorem blockDiagonal_target_params_heq (u : ∀ g, Fin (S g).length → ℂ) :
    HEq (flatParameter B (blockDiagonalRefinement B S σ) (fun g => permutedParameter (σ g) (u g)))
      (permutedParameter w (flatParameter B S u)) := by
  refine params_heq_of_cast (blockDiagonal_target_shape B S σ) _ _ fun k => ?_
  obtain ⟨q, rfl⟩ := (B.flattenBlockEquiv S).surjective k
  have key : ∀ q q' : (g : Fin B.length) × Fin (S g).length, q = q' →
      u q.1 ((σ q.1)⁻¹ q.2) = u q'.1 ((σ q'.1)⁻¹ q'.2) := by
    rintro q _ rfl
    rfl
  have key' : ∀ q q' : (g : Fin B.length) × Fin (S g).length, q = q' →
      u q.1 q.2 = u q'.1 q'.2 := by
    rintro q _ rfl
    rfl
  have h1 := key ((B.flattenBlockEquiv (blockDiagonalRefinement B S σ)).symm (e q)) q
    (Equiv.symm_apply_apply (B.flattenBlockEquiv (blockDiagonalRefinement B S σ)) q)
  have h2 := key' ((B.flattenBlockEquiv S).symm (w⁻¹ (e q))) ⟨q.1, (σ q.1)⁻¹ q.2⟩
    (symm_target_index B S σ q)
  exact h1.trans h2.symm

/-- The target of the block-diagonal permutation as the flattened permuted inner data. -/
def blockDiagonalTargetCast (u : ∀ g, Fin (S g).length → ℂ) :
    letI := T.topology
    (induced T (B.flatten (blockDiagonalRefinement B S σ))
        (Parabolic.flattenedSmoothFamily F T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)))
        (flatParameter B (blockDiagonalRefinement B S σ)
          (fun g => permutedParameter (σ g) (u g)))).representation.Equiv
      (induced T (permutedShape (B.flatten S) w) (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ))
        (permutedParameter w (flatParameter B S u))).representation :=
  inducedCast T (blockDiagonal_target_shape B S σ) (blockDiagonal_target_blocks_heq T B S δ σ)
    (blockDiagonal_target_params_heq B S σ u)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- Regrouping commutes with the block-diagonal permutation of the tensor factors: permuting
the flattened factors by `w` is regrouping after permuting the inner factors by the `σ g`. -/
theorem blockDiagonal_reindex_flatten (y : ∀ g, BlockTensor T (S g) (δ g)) :
    PiTensorProduct.reindex ℂ
        (fun k => (δ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2 : Type uV)) w
        (Parabolic.flattenCoefficientTensor B S (fun g j => (δ g j : Type uV))
          (PiTensorProduct.tprod ℂ y)) =
      blockTensorCast T (blockDiagonal_target_shape B S σ) (blockDiagonal_target_blocks_heq T B S δ σ)
        (Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
          (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV))
          (PiTensorProduct.tprod ℂ (fun g =>
            PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g) (y g)))) := by
  let V (g : Fin B.length) (j : Fin (S g).length) := (δ g j : Type uV)
  let E := Parabolic.flattenCoefficientTensor B S V
  let E' := Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
    (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV))
  let Rw := PiTensorProduct.reindex ℂ
    (fun k => (δ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2 : Type uV)) w
  let C := blockTensorCast T (blockDiagonal_target_shape B S σ)
    (blockDiagonal_target_blocks_heq T B S δ σ)
  let M := PiTensorProduct.map (fun g => (PiTensorProduct.reindex ℂ (fun j => V g j) (σ g)).toLinearMap)
  have h : Rw.toLinearMap.comp E.toLinearMap = C.toLinearMap.comp (E'.toLinearMap.comp M) := by
    let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun g => Fin (S g).length) (fun q => V q.1 q.2)
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := R.surjective x
    suffices h : (Rw.toLinearMap.comp E.toLinearMap).comp R.toLinearMap =
        (C.toLinearMap.comp (E'.toLinearMap.comp M)).comp R.toLinearMap from LinearMap.congr_fun h z
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    change Rw (E (R (PiTensorProduct.tprod ℂ a))) = C (E' (M (R (PiTensorProduct.tprod ℂ a))))
    have hRa := FiniteTensor.sigmaRegroupLinearEquiv_tprod ℂ (fun g => Fin (S g).length)
      (fun q => V q.1 q.2) a
    have hL : E (R (PiTensorProduct.tprod ℂ a)) =
        PiTensorProduct.tprod ℂ (fun k => a ⟨((B.flattenBlockEquiv S).symm k).1,
          ((B.flattenBlockEquiv S).symm k).2⟩) :=
      (congrArg E hRa).trans (Parabolic.flattenCoefficientTensor_tprod B S V (fun g j => a ⟨g, j⟩))
    have hL2 := PiTensorProduct.reindex_tprod (R := ℂ)
      (s := fun k => (δ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2 : Type uV))
      w (fun k => a ⟨((B.flattenBlockEquiv S).symm k).1, ((B.flattenBlockEquiv S).symm k).2⟩)
    have hM : M (R (PiTensorProduct.tprod ℂ a)) =
        PiTensorProduct.tprod ℂ (fun g => PiTensorProduct.tprod ℂ
          (fun j => a ⟨g, (σ g).symm j⟩)) := by
      refine (congrArg M hRa).trans ?_
      refine (PiTensorProduct.map_tprod _ _).trans ?_
      congr 1
      funext g
      exact PiTensorProduct.reindex_tprod (σ g) _
    have hR2 := Parabolic.flattenCoefficientTensor_tprod B (blockDiagonalRefinement B S σ)
      (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV)) (fun g j => a ⟨g, (σ g).symm j⟩)
    have key : ∀ r r' : (g : Fin B.length) × Fin (S g).length, r = r' → HEq (a r) (a r') := by
      rintro r _ rfl
      rfl
    have hsig : ∀ (r : (g : Fin B.length) × Fin (S g).length) {q}, r = q →
        (⟨r.1, (σ r.1).symm r.2⟩ : (g : Fin B.length) × Fin (S g).length) =
          ⟨q.1, (σ q.1)⁻¹ q.2⟩ := by
      rintro r _ rfl
      rfl
    have hR3 := blockTensorCast_tprod T (blockDiagonal_target_shape B S σ)
      (blockDiagonal_target_blocks_heq T B S δ σ)
      (fun k => a ⟨((B.flattenBlockEquiv (blockDiagonalRefinement B S σ)).symm k).1,
        (σ _).symm ((B.flattenBlockEquiv (blockDiagonalRefinement B S σ)).symm k).2⟩)
      (fun k => a ⟨((B.flattenBlockEquiv S).symm ((blockDiagonalPermutation B S σ).symm k)).1,
        ((B.flattenBlockEquiv S).symm ((blockDiagonalPermutation B S σ).symm k)).2⟩) (fun i k hik => by
          obtain ⟨q, rfl⟩ := (B.flattenBlockEquiv S).surjective i
          have hk : k = e q := Fin.ext hik.symm
          subst hk
          have h1 := key ⟨((B.flattenBlockEquiv (blockDiagonalRefinement B S σ)).symm (e q)).1,
              (σ _).symm ((B.flattenBlockEquiv (blockDiagonalRefinement B S σ)).symm (e q)).2⟩
            ⟨q.1, (σ q.1)⁻¹ q.2⟩ (hsig _ (Equiv.symm_apply_apply
              (B.flattenBlockEquiv (blockDiagonalRefinement B S σ)) q))
          have h2 := key ⟨((B.flattenBlockEquiv S).symm ((blockDiagonalPermutation B S σ).symm (e q))).1,
              ((B.flattenBlockEquiv S).symm ((blockDiagonalPermutation B S σ).symm (e q))).2⟩ ⟨q.1, (σ q.1)⁻¹ q.2⟩
            (symm_target_index B S σ q)
          exact h1.trans h2.symm)
    exact (congrArg Rw hL).trans (hL2.trans
      (hR3.symm.trans (congrArg C ((congrArg E' hM).trans hR2)).symm))
  exact (LinearMap.congr_fun h (PiTensorProduct.tprod ℂ y)).trans
    (congrArg (fun z => C (E' z)) (PiTensorProduct.map_tprod _ y))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- Intertwining integrals in stages: the intertwining integral of the block-diagonal
permutation on a section obtained by induction in stages is the transport of the section
obtained by induction in stages from the induced map of the inner integrals. -/
theorem blockDiagonal_integral_inStages [MeasurableSpace F.Carrier]
    (hF : letI := T.topology; BorelSpace F.Carrier) (μ : MeasureTheory.Measure F.Carrier)
    [MeasureTheory.SigmaFinite μ] (u : ∀ g, Fin (S g).length → ℂ)
    (hδ : letI := T.topology; ∀ g j, (δ g j).IsAdmissible)
    (A : ∀ g, InducedMap T (S g) (δ g) (u g) (permutedBlocks (σ g) (δ g))
      (permutedParameter (σ g) (u g)))
    (hA : ∀ g, IsIntertwiningIntegral μ (σ g) (δ g) (u g) (A g))
    (Af : InducedMap T (B.flatten S) (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S u) (permutedBlocks w (Parabolic.flattenedSmoothFamily F T B S δ))
      (permutedParameter w (flatParameter B S u)))
    (hAf : IsIntertwiningIntegral μ w (Parabolic.flattenedSmoothFamily F T B S δ)
      (flatParameter B S u) Af)
    (F' : induced T B (innerBlocks T B S δ u) 0) :
    Af (coarseStagesEquiv T B S δ u F') =
      blockDiagonalTargetCast T B S δ σ u
        (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
          (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g))
          (inducedBlockMap (B := B) (π := innerBlocks T B S δ u)
            (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
              (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)))
            (fun g => A g) 0 F')) := by
  let := T.topology
  apply compactRestriction_injective
  funext x
  change inducedEval (Af (coarseStagesEquiv T B S δ u F')) x.val =
    inducedEval (blockDiagonalTargetCast T B S δ σ u _) x.val
  have hv := blockDiagonal_integral_value T B S δ σ hF μ u hδ A hA Af hAf F' x.val
  have hv' : inducedEval (Af (coarseStagesEquiv T B S δ u F')) x.val =
      PiTensorProduct.reindex ℂ
        (fun k => (Parabolic.flattenedSmoothFamily F T B S δ k : Type uV)) w
        (stagesIntegralValue T B S δ σ u A (inducedEval F' x.val)) := by
    rw [← hv]
    exact (LinearEquiv.apply_symm_apply _ _).symm
  rw [hv', blockDiagonalTargetCast, inducedCast_eval, coarseStagesEquiv_eval,
    flattenInnerEvaluation_eq, inducedEval_inducedBlockMap]
  generalize inducedEval F' x.val = v
  change PiTensorProduct.reindex ℂ
      (fun k => (δ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2 : Type uV)) w
      (stagesIntegralValue T B S δ σ u A v) =
    blockTensorCast T (blockDiagonal_target_shape B S σ) (blockDiagonal_target_blocks_heq T B S δ σ)
      (stagesTensorEvaluation T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)) 1
        (PiTensorProduct.map (fun g => (A g).toLinearMap) v))
  let Rw := PiTensorProduct.reindex ℂ
    (fun k => (δ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2 : Type uV)) w
  let C := blockTensorCast T (blockDiagonal_target_shape B S σ)
    (blockDiagonal_target_blocks_heq T B S δ σ)
  let STE := stagesTensorEvaluation T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)) 1
  let MA := PiTensorProduct.map (fun g => (A g).toLinearMap)
  suffices h : Rw.toLinearMap.comp (stagesIntegralValue T B S δ σ u A) =
      C.toLinearMap.comp (STE.comp MA) from LinearMap.congr_fun h v
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro φ
  change Rw (stagesIntegralValue T B S δ σ u A (PiTensorProduct.tprod ℂ φ)) =
    C (STE (MA (PiTensorProduct.tprod ℂ φ)))
  have h1 := stagesIntegralValue_tprod T B S δ σ u A φ
  have h2 := blockDiagonal_reindex_flatten T B S δ σ (fun g =>
    (PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g)).symm (inducedEval (A g (φ g)) 1))
  have h3 : MA (PiTensorProduct.tprod ℂ φ) = PiTensorProduct.tprod ℂ (fun g => A g (φ g)) :=
    PiTensorProduct.map_tprod _ _
  have h4 := stagesTensorEvaluation_tprod T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (u g)) 1
    (fun g => A g (φ g))
  have h5 : (fun g => PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g)
      ((PiTensorProduct.reindex ℂ (fun j => (δ g j : Type uV)) (σ g)).symm
        (inducedEval (A g (φ g)) 1))) = fun g => inducedEval (A g (φ g)) 1 :=
    funext fun g => LinearEquiv.apply_symm_apply _ _
  refine (congrArg Rw h1).trans (h2.trans ?_)
  refine Eq.trans ?_ (congrArg C ((congrArg STE h3).trans h4)).symm
  exact congrArg (fun z => C (Parabolic.flattenCoefficientTensor B (blockDiagonalRefinement B S σ)
    (fun g j => (permutedBlocks (σ g) (δ g) j : Type uV)) (PiTensorProduct.tprod ℂ z))) h5

end Target

end Langlands.NormalizedIntertwining
