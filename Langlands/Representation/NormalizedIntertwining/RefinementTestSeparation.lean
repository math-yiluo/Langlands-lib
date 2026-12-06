import Langlands.Representation.NormalizedIntertwining.RefinementInducedEquiv
import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.Parabolic.QuotientCompactProof
import Langlands.Representation.Shahidi.IntertwiningPadic

/-! # Separation by evaluations on the compact block Levi -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)

/-- The product of the integral maximal compact subgroups of the block groups. -/
def maximalCompactLevi : Subgroup (B.Levi F.Carrier) :=
  Subgroup.pi Set.univ (fun i => maximalCompact T (B.size i))

variable (π : Blocks.{uF, max uF uV} T B) (δ : ∀ i, Blocks.{uF, uV} T (S i))
  (v : ∀ i, Fin (S i).length → ℝ)

private theorem blockRefinementEval_translate :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (i : Fin B.length) (m : GeneralLinear (B.size i) F.Carrier) (y : π i),
      blockRefinementEval T B S π δ v e i ((π i).representation m y) =
        Induction.eval ((S i).parabolic F.Carrier) _ (SmoothRep.equivOfIso (e i) y) m := by
  let := T.topology
  intro e i m y
  let := T.generalLinearTopologicalGroup (B.size i)
  let E := SmoothRep.equivOfIso (e i)
  let σ := twist (T.parabolicHalfModulus (S i))
    (((S i).blockTensor (fun j => (T.twistedBlocks (S i) (δ i) (v i) j).representation)).comp
      ((S i).leviProjection F.Carrier))
  have h := LinearMap.congr_fun (E.isIntertwining' m) y
  change E ((π i).representation m y) =
    (T.twistedProductInduced (S i) (δ i) (v i)).representation m (E y) at h
  change Induction.eval ((S i).parabolic F.Carrier) σ (E ((π i).representation m y)) 1 = _
  refine (congrArg (fun f => Induction.eval ((S i).parabolic F.Carrier) σ f 1) h).trans ?_
  exact congrArg (Induction.eval ((S i).parabolic F.Carrier) σ (E y)) (one_mul m)

set_option maxHeartbeats 1200000 in
/-- Translated evaluations of the refined sections on the compact Levi separate
the coefficient vectors of the coarse induction. -/
theorem refinementCoefficientEval_compact_separates :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (x : BlockTensor T B π),
      (∀ m : maximalCompactLevi T B,
        refinementCoefficientEval T B S π δ v e
          (blockTensorRepresentation T B π m.val x) = 0) →
      x = 0 := by
  let := T.topology
  let : ∀ i : Fin B.length, IsTopologicalGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup (B.size i)
  let : ∀ i : Fin B.length, NonarchimedeanGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearNonarchimedean (B.size i)
  let : ∀ i : Fin B.length, LocallyCompactSpace (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearLocallyCompactSpace (B.size i)
  let P (i : Fin B.length) := (S i).parabolic F.Carrier
  let : ∀ i, CompactSpace (Induction.LeftQuotient (P i)) :=
    fun i => Parabolic.parabolicQuotientCompact F T (S i)
  intro e x hx
  let E (i : Fin B.length) := SmoothRep.equivOfIso (e i)
  let σ (i : Fin B.length) : Representation ℂ (P i) (BlockTensor T (S i) (δ i)) :=
    twist (T.parabolicHalfModulus (S i))
      (((S i).blockTensor (fun j =>
        (T.twistedBlocks (S i) (δ i) (v i) j).representation)).comp
          ((S i).leviProjection F.Carrier))
  let C := PiTensorProduct.congr (fun i =>
    show (π i : Type (max uF uV)) ≃ₗ[ℂ] Induction.SmoothFunctions (P i) (σ i)
    from (E i).toLinearEquiv)
  let M := Induction.finiteProductTensorMap P σ
  let R := Parabolic.flattenCoefficientTensor B S (fun i j => (δ i j : Type uV))
  have hEval (m : B.Levi F.Carrier) :
      (refinementCoefficientEval T B S π δ v e).comp (blockTensorRepresentation T B π m) =
        R.toLinearMap.comp
          ((Induction.FiniteProductTensorBijective.evalLinear _ _ m).comp
            (M.toLinearMap.comp C.toLinearMap)) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    change refinementCoefficientEval T B S π δ v e
        (blockTensorRepresentation T B π m (PiTensorProduct.tprod ℂ y)) =
      R (Induction.eval _ _ (M (C (PiTensorProduct.tprod ℂ y))) m)
    rw [BlockShape.blockTensor_tprod, PiTensorProduct.congr_tprod]
    change R (PiTensorProduct.map (blockRefinementEval T B S π δ v e)
        (PiTensorProduct.tprod ℂ (fun i => (π i).representation (m i) (y i)))) =
      R (Induction.eval _ _
        (Induction.finiteProductTensorMap P σ (PiTensorProduct.tprod ℂ (fun i => E i (y i)))) m)
    rw [PiTensorProduct.map_tprod, Induction.finiteProductTensorMap_tprod_eval]
    apply congrArg (fun z => R (PiTensorProduct.tprod ℂ z))
    funext i
    exact blockRefinementEval_translate T B S π δ v e i (m i) (y i)
  have hcompact (m : maximalCompactLevi T B) : Induction.eval _ _ (M (C x)) m.val = 0 := by
    have hm := LinearMap.congr_fun (hEval m.val) x
    change refinementCoefficientEval T B S π δ v e (blockTensorRepresentation T B π m.val x) =
      R (Induction.eval _ _ (M (C x)) m.val) at hm
    apply R.injective
    exact hm.symm.trans ((hx m).trans R.map_zero.symm)
  have hall (m : B.Levi F.Carrier) : Induction.eval _ _ (M (C x)) m = 0 := by
    choose q hq k hk heq using fun i => exists_parabolic_mul_maximalCompact T (S i) (m i)
    let qP : Subgroup.pi Set.univ P := ⟨q, fun i _ => hq i⟩
    let kK : maximalCompactLevi T B := ⟨k, fun i _ => hk i⟩
    have hm : m = qP.val * kK.val := funext heq
    rw [hm, Induction.eval_covariant, hcompact kK, map_zero]
  have hzero : M (C x) = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    exact funext hall
  apply C.injective
  apply Induction.FiniteProductTensorBijective.finiteProductTensorMap_injective σ
  exact hzero.trans ((congrArg M C.map_zero).trans M.map_zero).symm

/-- The compact translates of fine smooth-dual evaluations separate the
coefficient vectors of the coarse induction. -/
theorem refinementScalarTests_separate :
    letI := T.topology
    ∀ (e : ∀ i, π i ≅ T.twistedProductInduced (S i) (δ i) (v i))
      (x : BlockTensor T B π),
      (∀ (m : maximalCompactLevi T B)
        (ℓ : SmoothDual (blockTensorRepresentation T (B.flatten S)
          (Parabolic.flattenedSmoothFamily F T B S δ))),
        ℓ.val (refinementCoefficientEval T B S π δ v e
          (blockTensorRepresentation T B π m.val x)) = 0) →
      x = 0 := by
  let := T.topology
  let := T.leviTopologicalGroup (B.flatten S)
  intro e x hx
  apply refinementCoefficientEval_compact_separates T B S π δ v e x
  intro m
  let A := Parabolic.flattenedSmoothFamily F T B S δ
  let ρ := blockTensorRepresentation T (B.flatten S) A
  have hρ : IsSmooth ρ := FiniteTensor.isSmooth_external _ (fun i => (A i).property)
  apply smoothBidual_injective_of_compact_cofinal (T.leviCompactOpenCofinal _) ρ hρ
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  exact (hx m ℓ).trans (map_zero ℓ.val).symm

end Langlands.NormalizedIntertwining
