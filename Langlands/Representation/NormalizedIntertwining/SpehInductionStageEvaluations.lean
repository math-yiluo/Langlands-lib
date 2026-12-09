import Langlands.Representation.Parabolic.OrderedRefinementTensorInduction

/-! Evaluation of the ordered comparison from iterated to fine induction. -/

noncomputable section

namespace Langlands.Parabolic

open GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {n : ℕ} (C B : BlockShape n) (S : BlockRefinement B)
  (e : ((i : Fin B.length) × Fin (S i).length) ≃ Fin C.length)
  (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
  (hc : ∀ i j x, B.index i ((S i).index j x) =
    C.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))

set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluate each inner induced function at the identity and then undo the
rank-aware regrouping of the fine tensor. -/
def orderedRefinementTensorEvaluation :
    letI := T.topology
    ∀ ξ : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size i) F.Carrier),
      let A := orderedRefinementTensorFactors F T C B S e hs ξ
      PiTensorProduct ℂ (RefinedInductionTensor.BlockFunctions F T B S A) →ₗ[ℂ]
        PiTensorProduct ℂ (fun i => (ξ i : Type uV)) := by
  let := T.topology
  let : ∀ i : Fin B.length, IsTopologicalGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup (B.size i)
  intro ξ
  exact (FiniteTensor.glRefinementLinearEquiv F T C B S e hs ξ).symm.toLinearMap.comp
    (PiTensorProduct.map (fun i => Induction.FiniteProductTensorBijective.evalLinear
      ((S i).parabolic F.Carrier) _ 1))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse of the ordered tensor comparison applies the inner evaluations
at the identity to the outer function value. -/
theorem orderedRefinementTensorInductionEquiv_symm_eval :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ξ : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size i) F.Carrier))
      (f : Induction.SmoothFunctions (B.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus B)
          ((RefinedInductionTensor.externalRepresentation F T B S
            (orderedRefinementTensorFactors F T C B S e hs ξ)).comp
              (B.leviProjection F.Carrier))))
      (g : GeneralLinear n F.Carrier),
      Induction.eval _ _
        ((orderedRefinementTensorInductionEquiv F T C B S e hs hc ξ).symm f) g =
        orderedRefinementTensorEvaluation T C B S e hs ξ (Induction.eval _ _ f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.leviTopologicalGroup B
  let : ∀ i : Fin B.length, IsTopologicalGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup (B.size i)
  intro ξ f g
  let A := orderedRefinementTensorFactors F T C B S e hs ξ
  let σ := C.blockTensor (fun i => (ξ i).representation)
  let E₀ := FiniteTensor.glRefinementEquiv F T C B S e hs ξ
  let E₁ : Representation.Equiv
      (T.normalizedRefinedInduced B S
        (σ.comp (C.leviRefinementEquiv B S e hs F.Carrier).symm.toMonoidHom))
      (RefinedInductionTensor.refinedRepresentation F T B S A) :=
    Induction.smoothInducedEquiv (refinedParabolic F.Carrier B S)
      (twistEquiv (T.refinedParabolicHalfModulus B S)
        (Representation.Equiv.mk E₀.toLinearEquiv
          (fun q => E₀.isIntertwining' (refinedLeviProjection F.Carrier B S q))))
  let E₂ := (refinedInductionTensor.{uF, uV} p F T n B S A).some
  have hσ : IsSmooth σ := FiniteTensor.isSmooth_external _ (fun i => (ξ i).property)
  change Induction.eval _ _ (orderedRefinementInductionEquiv F T C B S e hs hc σ hσ
    ((T.normalizedParabolicInducedEquiv B (E₁.trans E₂.val)).symm f)) g = _
  rw [orderedRefinementInductionEquiv_eval]
  let h := Induction.eval _ _ f g
  let ρ := RefinedInductionTensor.normalizedRefinedInducingRepresentation F T B S A
  let M := (Induction.FiniteProductTensorBijective.evalLinear
    (refinedParabolic F.Carrier B S) ρ 1).comp E₂.val.symm.toLinearEquiv.toLinearMap
  let L := PiTensorProduct.map (fun i => Induction.FiniteProductTensorBijective.evalLinear
    ((S i).parabolic F.Carrier) (RefinedInductionTensor.blockInducingRepresentation F T B S A i)
    1)
  change E₀.symm (M h) = E₀.symm (L h)
  have hML : M = L := by
    ext v
    change Induction.eval _ ρ (E₂.val.symm (PiTensorProduct.tprod ℂ v)) 1 =
      PiTensorProduct.map _ (PiTensorProduct.tprod ℂ v)
    rw [PiTensorProduct.map_tprod]
    exact E₂.property v 1
  rw [hML]

end Langlands.Parabolic
