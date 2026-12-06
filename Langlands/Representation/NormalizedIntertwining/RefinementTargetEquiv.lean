import Langlands.Representation.NormalizedIntertwining.RefinementCompactChart
import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-! # The target equivalence for refinement of normalized induction -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ}

section Transport

variable {D D' : BlockShape N} {δ : Blocks.{uF, uV} T D} {δ' : Blocks.{uF, uV} T D'}

private theorem blockFamily_heq (h : D = D')
    (hδ : ∀ i, HEq (δ i) (δ' (Fin.cast (congrArg BlockShape.length h) i))) :
    HEq δ δ' := by
  cases h
  exact heq_of_eq (funext fun i => eq_of_heq (hδ i))

private def transportCoefficient (h : D = D') (hδ : HEq δ δ') :
    BlockTensor T D δ ≃ₗ[ℂ] BlockTensor T D' δ' := by
  cases h
  cases hδ
  exact LinearEquiv.refl ℂ _

private theorem transportCoefficient_tprod (h : D = D') (hδ : HEq δ δ')
    (x : ∀ i, (δ i : Type uV)) (y : ∀ i, (δ' i : Type uV))
    (hxy : ∀ i, HEq (x i) (y (Fin.cast (congrArg BlockShape.length h) i))) :
    transportCoefficient T h hδ (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ y := by
  cases h
  cases hδ
  exact congrArg (PiTensorProduct.tprod ℂ) (funext fun i => eq_of_heq (hxy i))

variable {t : Fin D.length → ℂ} {t' : Fin D'.length → ℂ}

private theorem parameter_heq (h : D = D')
    (ht : ∀ i, t i = t' (Fin.cast (congrArg BlockShape.length h) i)) : HEq t t' := by
  cases h
  exact heq_of_eq (funext ht)

private def transportInduced (h : D = D') (hδ : HEq δ δ') (ht : HEq t t') :
    letI := T.topology
    (induced T D δ t).representation.Equiv (induced T D' δ' t').representation := by
  cases h
  cases hδ
  cases ht
  exact Representation.Equiv.refl _

private theorem transportInduced_eval (h : D = D') (hδ : HEq δ δ') (ht : HEq t t')
    (f : induced T D δ t) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    inducedEval (transportInduced T h hδ ht f) g =
      transportCoefficient T h hδ (inducedEval f g) := by
  cases h
  cases hδ
  cases ht
  rfl

end Transport

variable (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

local notation "Bσ" => permutedShape B σ
local notation "Sσ" => permutedRefinement B S σ
local notation "D" => B.flatten S
local notation "τ" => refinedPermutation B S σ

private def unpermuteInnerIndex (q : (i : Fin B.length) × Fin (S (σ⁻¹ i)).length) :
    (i : Fin B.length) × Fin (S i).length :=
  ⟨σ⁻¹ q.1, q.2⟩

private theorem permutedFlatten_length :
    ((Bσ).flatten Sσ).length = (B.flatten S).length :=
  (congrArg BlockShape.length (permutedShape_flatten B S σ)).trans rfl

private theorem permutedFlatten_index_match (k : Fin ((Bσ).flatten Sσ).length) :
    (B.flattenBlockEquiv S).symm
      ((τ).symm (Fin.cast (permutedFlatten_length B S σ) k)) =
      unpermuteInnerIndex B S σ (((Bσ).flattenBlockEquiv Sσ).symm k) := by
  obtain ⟨q, rfl⟩ := ((Bσ).flattenBlockEquiv Sσ).surjective k
  have hq : Fin.cast (permutedFlatten_length B S σ) ((Bσ).flattenBlockEquiv Sσ q) =
      permutedFlattenBlockEquiv B S σ q :=
    Fin.ext (permutedFlattenBlockEquiv_val B S σ q).symm
  calc
    _ = (B.flattenBlockEquiv S).symm ((τ).symm (permutedFlattenBlockEquiv B S σ q)) :=
      congrArg (fun z => (B.flattenBlockEquiv S).symm ((τ).symm z)) hq
    _ = (B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨σ⁻¹ q.1, q.2⟩) :=
      congrArg (B.flattenBlockEquiv S).symm ((τ).symm_apply_apply _)
    _ = unpermuteInnerIndex B S σ q :=
      (B.flattenBlockEquiv S).symm_apply_apply _
    _ = _ := (congrArg (unpermuteInnerIndex B S σ)
      (((Bσ).flattenBlockEquiv Sσ).symm_apply_apply q)).symm

variable (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ)

local notation "δσ" => (fun i => δ (σ⁻¹ i))
local notation "vσ" => (fun i => v (σ⁻¹ i))
local notation "δD" => Parabolic.flattenedSmoothFamily F T B S δ

private theorem permutedFlatten_family_heq :
    HEq (Parabolic.flattenedSmoothFamily F T Bσ Sσ δσ)
      (permutedBlocks τ δD) := by
  apply blockFamily_heq T (permutedShape_flatten B S σ)
  intro k
  let C (r : (i : Fin B.length) × Fin (S i).length) := δ r.1 r.2
  have hC (r r' : (i : Fin B.length) × Fin (S i).length) (h : r = r') :
      HEq (C r) (C r') := by
    cases h
    rfl
  exact hC _ _ (permutedFlatten_index_match B S σ k).symm

private theorem permutedFlatten_parameter_heq (s : Fin B.length → ℂ) :
    HEq (refinedParameter Bσ Sσ vσ (permutedParameter σ s))
      (permutedParameter τ (refinedParameter B S v s)) := by
  apply parameter_heq (permutedShape_flatten B S σ)
  intro k
  let z (r : (i : Fin B.length) × Fin (S i).length) : ℂ := s r.1 + (v r.1 r.2 : ℂ)
  exact congrArg z (permutedFlatten_index_match B S σ k).symm

set_option maxHeartbeats 1000000 in
private theorem permutedFlatten_coefficient_reindex :
    let V := fun i j => (δ i j : Type uV)
    let Vσ := fun i j => V (σ⁻¹ i) j
    ∀ x : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (V i)),
      transportCoefficient T (permutedShape_flatten B S σ)
        (permutedFlatten_family_heq T B S σ δ)
        (Parabolic.flattenCoefficientTensor Bσ Sσ Vσ
          (PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ x)) =
      PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
        (Parabolic.flattenCoefficientTensor B S V x) := by
  intro V Vσ x
  let A := Parabolic.flattenCoefficientTensor B S V
  let C := Parabolic.flattenCoefficientTensor Bσ Sσ Vσ
  let L := transportCoefficient T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq T B S σ δ)
  let Q := PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ
  let M := PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length)
    (fun q => V q.1 q.2)
  change L (C (Q x)) = M (A x)
  obtain ⟨y, rfl⟩ := R.surjective x
  suffices h : (L.toLinearMap.comp (C.toLinearMap.comp Q.toLinearMap)).comp R.toLinearMap =
      (M.toLinearMap.comp A.toLinearMap).comp R.toLinearMap by
    exact LinearMap.congr_fun h y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change L (C (Q (R (PiTensorProduct.tprod ℂ x)))) =
    M (A (R (PiTensorProduct.tprod ℂ x)))
  simp only [R, FiniteTensor.sigmaRegroupLinearEquiv_tprod, Q, PiTensorProduct.reindex_tprod,
    A, Parabolic.flattenCoefficientTensor_tprod]
  have hC := Parabolic.flattenCoefficientTensor_tprod Bσ Sσ Vσ (fun i j => x ⟨σ⁻¹ i, j⟩)
  have hM := PiTensorProduct.reindex_tprod τ (R := ℂ) (s := fun k => (δD k : Type uV))
    (fun k => x ((B.flattenBlockEquiv S).symm k))
  refine (congrArg L hC).trans (?_ : _ = M _)
  refine (transportCoefficient_tprod T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq T B S σ δ) _ _ ?_).trans hM.symm
  intro k
  have hx {i j : (i : Fin B.length) × Fin (S i).length} (h : i = j) :
      HEq (x i) (x j) := by
    cases h
    rfl
  exact hx (permutedFlatten_index_match B S σ k).symm

/-- Refining the target induction for the coarse permutation gives the
target induction for the refined permutation. -/
def refinementTargetEquiv (s : Fin B.length → ℂ) :
    letI := T.topology
    (∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) →
      (induced T Bσ (permutedBlocks σ π) (permutedParameter σ s)).representation.Equiv
        (induced T (permutedShape D τ) (permutedBlocks τ δD)
          (permutedParameter τ (refinedParameter B S v s))).representation :=
  letI := T.topology
  fun e =>
    (refinementSourceEquiv T Bσ Sσ (permutedBlocks σ π) δσ vσ
      (permutedParameter σ s) (fun i => e (σ⁻¹ i))).trans
      (transportInduced T (permutedShape_flatten B S σ)
        (permutedFlatten_family_heq T B S σ δ) (permutedFlatten_parameter_heq B S σ v s))

/-- The parameter-independent coefficient map for the target equivalence. -/
def refinementTargetCoefficientEval :
    letI := T.topology
    (∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i)) →
      BlockTensor T Bσ (permutedBlocks σ π) →ₗ[ℂ]
        BlockTensor T (permutedShape D τ) (permutedBlocks τ δD) :=
  letI := T.topology
  fun e =>
    (transportCoefficient T (permutedShape_flatten B S σ)
        (permutedFlatten_family_heq T B S σ δ)).toLinearMap.comp
      (refinementCoefficientEval T Bσ Sσ (permutedBlocks σ π) δσ vσ (fun i => e (σ⁻¹ i)))

set_option maxHeartbeats 1000000 in
/-- Reindexing coarse coefficient values before refinement gives the same
tensor as reindexing after refinement by the lifted permutation. -/
theorem refinementTargetCoefficientEval_reindex :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (x : BlockTensor T B π),
      refinementTargetCoefficientEval T B S σ π δ v e
        (PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ x) =
      PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
        (refinementCoefficientEval T B S π δ v e x) := by
  let := T.topology
  intro e x
  let O := PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
  let M := PiTensorProduct.reindex ℂ (fun k => (δD k : Type uV)) τ
  let V := fun i j => (δ i j : Type uV)
  let A := Parabolic.flattenCoefficientTensor B S V
  let C := Parabolic.flattenCoefficientTensor Bσ Sσ (fun i => V (σ⁻¹ i))
  let L := transportCoefficient T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq T B S σ δ)
  let Q := PiTensorProduct.reindex ℂ (fun i => PiTensorProduct ℂ (V i)) σ
  let E := blockRefinementEval T B S π δ v e
  let Eσ := blockRefinementEval T Bσ Sσ (permutedBlocks σ π) δσ vσ (fun i => e (σ⁻¹ i))
  change L (C (PiTensorProduct.map Eσ (O x))) = M (A (PiTensorProduct.map E x))
  have hQ : PiTensorProduct.map Eσ (O x) = Q (PiTensorProduct.map E x) :=
    PiTensorProduct.map_reindex E σ x
  exact (congrArg (fun z => L (C z)) hQ).trans
    (permutedFlatten_coefficient_reindex T B S σ δ _)

/-- The target equivalence applies the same coefficient map at each evaluation
point and at each value of the unramified parameter. -/
theorem refinementTargetEquiv_eval (s : Fin B.length → ℂ) :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (f : induced T Bσ (permutedBlocks σ π) (permutedParameter σ s))
      (g : GeneralLinear N F.Carrier),
      inducedEval (refinementTargetEquiv T B S σ π δ v s e f) g =
        refinementTargetCoefficientEval T B S σ π δ v e (inducedEval f g) := by
  let := T.topology
  intro e f g
  let Y := refinementSourceEquiv T Bσ Sσ (permutedBlocks σ π) δσ vσ
    (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f
  let L := transportCoefficient T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq T B S σ δ)
  exact (transportInduced_eval T (permutedShape_flatten B S σ)
    (permutedFlatten_family_heq T B S σ δ) (permutedFlatten_parameter_heq B S σ v s) Y g).trans
      (congrArg L (refinementSourceEquiv_eval T Bσ Sσ (permutedBlocks σ π) δσ vσ
        (permutedParameter σ s) (fun i => e (σ⁻¹ i)) f g))

/-- Compact restriction of the target equivalence uses the fixed coefficient map
at every point of the maximal compact subgroup. -/
theorem compactRestriction_refinementTargetEquiv :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (s : Fin B.length → ℂ)
      (f : induced T Bσ (permutedBlocks σ π) (permutedParameter σ s)),
      compactRestriction (refinementTargetEquiv T B S σ π δ v s e f) =
        mapCompactChart (refinementTargetCoefficientEval T B S σ π δ v e)
          (compactRestriction f) := by
  let := T.topology
  intro e s f
  funext k
  exact refinementTargetEquiv_eval T B S σ π δ v s e f k

end Langlands.NormalizedIntertwining
