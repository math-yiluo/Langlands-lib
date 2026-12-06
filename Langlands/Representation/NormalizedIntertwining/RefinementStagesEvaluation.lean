import Langlands.Representation.Parabolic.FlattenedProductInduction

/-! # Evaluation in the consecutive refinement of normalized induction -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Parabolic

open GeneralLinear Geometric

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)

/-- Regroup the inner tensor coefficients into the consecutive flattened tensor. -/
def flattenCoefficientTensor
    (V : (i : Fin B.length) → Fin (S i).length → Type uV)
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)] :
    PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (V i)) ≃ₗ[ℂ]
      PiTensorProduct ℂ (fun k : Fin (B.flatten S).length =>
        V ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2) :=
  let W := fun q : Σ i, Fin (S i).length => V q.1 q.2
  (FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length) W).symm.trans
    (PiTensorProduct.reindex ℂ W (B.flattenBlockEquiv S))

@[simp]
theorem flattenCoefficientTensor_tprod
    (V : (i : Fin B.length) → Fin (S i).length → Type uV)
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)] (v : ∀ i j, V i j) :
    flattenCoefficientTensor B S V
      (PiTensorProduct.tprod ℂ (fun i => PiTensorProduct.tprod ℂ (v i))) =
      PiTensorProduct.tprod ℂ (fun k =>
        v ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2) := by
  rw [flattenCoefficientTensor, LinearEquiv.trans_apply,
    FiniteTensor.sigmaRegroupLinearEquiv_symm_tprod ℂ (fun i => Fin (S i).length)
      (fun q => V q.1 q.2) (fun q => v q.1 q.2),
    PiTensorProduct.reindex_tprod]

variable (C : letI := T.topology
  ∀ i j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size j) F.Carrier))

private abbrev groupedFactors : RefinedInductionTensor.Factors.{uF, uV} F T B S :=
  letI := T.topology
  fun i => FiniteTensor.externalSmoothObject (C i)

private abbrev flatLeviRepresentation :=
  letI := T.topology
  (B.flatten S).blockTensor (fun k => (flattenedSmoothFamily F T B S C k).representation)

private def flattenCoefficientEquiv :
    Representation.Equiv
      (RefinedInductionTensor.inducingRepresentation F T B S (groupedFactors T B S C))
      ((flatLeviRepresentation T B S C).comp (flattenedLeviEquiv F.Carrier B S).symm.toMonoidHom) := by
  letI := T.topology
  let V (i : Fin B.length) (j : Fin (S i).length) := (C i j : Type uV)
  let E := flattenCoefficientTensor B S V
  refine Representation.Equiv.mk E ?_
  intro m
  let R := FiniteTensor.sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length)
    (fun q => V q.1 q.2)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := R.surjective x
  suffices h : (E.toLinearMap.comp
      (RefinedInductionTensor.inducingRepresentation F T B S (groupedFactors T B S C) m)).comp
        R.toLinearMap =
      (((flatLeviRepresentation T B S C)
        ((flattenedLeviEquiv F.Carrier B S).symm m)).comp E.toLinearMap).comp R.toLinearMap by
    exact LinearMap.congr_fun h y
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change E (FiniteTensor.external (fun i => FiniteTensor.external
      (fun j => (C i j).representation)) ((refinedLeviEquiv F.Carrier B S).symm m)
      (R (PiTensorProduct.tprod ℂ v))) =
    FiniteTensor.external
      (fun k => (flattenedSmoothFamily F T B S C k).representation)
      ((flattenedLeviProductEquiv F.Carrier B S).symm
        ((refinedLeviEquiv F.Carrier B S).symm m))
      (E (R (PiTensorProduct.tprod ℂ v)))
  simp only [R, FiniteTensor.sigmaRegroupLinearEquiv_tprod, E,
    FiniteTensor.external_tprod, flattenCoefficientTensor_tprod]
  erw [FiniteTensor.external_tprod
    (fun k => (flattenedSmoothFamily F T B S C k).representation) _
    (fun k => v ⟨((B.flattenBlockEquiv S).symm k).1, ((B.flattenBlockEquiv S).symm k).2⟩)]
  rfl

private def flattenRefinedInducedEquiv :
    letI := T.topology
    (RefinedInductionTensor.refinedRepresentation F T B S (groupedFactors T B S C)).Equiv
      (T.normalizedRefinedInduced B S
        ((flatLeviRepresentation T B S C).comp
          ((B.flatten S).leviRefinementEquiv B S (B.flattenBlockEquiv S)
            (fun a => (B.flatten_size_flattenBlockEquiv S a).symm) F.Carrier).symm.toMonoidHom)) := by
  letI := T.topology
  letI := T.leviTopologicalGroup B
  let E := flattenCoefficientEquiv T B S C
  exact Induction.smoothInducedEquiv (refinedParabolic F.Carrier B S)
    (twistEquiv (T.refinedParabolicHalfModulus B S)
      (Representation.Equiv.mk E.toLinearEquiv
        (fun q => by
          rw [FiniteTensor.leviRefinementEquiv_flatten]
          exact E.isIntertwining' (refinedLeviProjection F.Carrier B S q))))

private def pullbackFlattenCoefficientEquiv :
    letI := T.topology
    (RefinedInductionTensor.externalRepresentation F T B S (groupedFactors T B S C)).Equiv
      (T.normalizedRefinedInduced B S
        ((flatLeviRepresentation T B S C).comp
          ((B.flatten S).leviRefinementEquiv B S (B.flattenBlockEquiv S)
            (fun a => (B.flatten_size_flattenBlockEquiv S a).symm) F.Carrier).symm.toMonoidHom)) :=
  letI := T.topology
  ((refinedInductionTensor.{uF, uV} p F T N B S (groupedFactors T B S C)).some.val).symm.trans
    (flattenRefinedInducedEquiv T B S C)

/-- Flatten normalized induction in stages with its tensor coefficient map
specified by the consecutive ordering. -/
def flattenProductInduction :
    letI := T.topology
    (T.normalizedProductInduced B (fun i =>
      T.normalizedProductInduced (S i) (fun j => (C i j).representation))).Equiv
      (T.normalizedProductInduced (B.flatten S)
        (fun k => (flattenedSmoothFamily F T B S C k).representation)) := by
  letI := T.topology
  let e := B.flattenBlockEquiv S
  let hs := fun a => (B.flatten_size_flattenBlockEquiv S a).symm
  have hc : ∀ i j (x : Fin ((S i).size j)),
      B.index i ((S i).index j x) =
        (B.flatten S).index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x) :=
    fun i j x => B.index_index_eq_flatten S ⟨i, j⟩ x
  have hC : IsSmooth (flatLeviRepresentation T B S C) :=
    FiniteTensor.isSmooth_external _ (fun k => (flattenedSmoothFamily F T B S C k).property)
  exact (T.normalizedParabolicInducedEquiv B (pullbackFlattenCoefficientEquiv T B S C)).trans
    (orderedRefinementInductionEquiv F T (B.flatten S) B S e hs hc
      (flatLeviRepresentation T B S C) hC)

/-- Evaluate each inner section and then regroup the resulting tensor coefficients. -/
def flattenInnerEvaluation (m : B.Levi F.Carrier) :
    letI := T.topology
    PiTensorProduct ℂ (RefinedInductionTensor.BlockFunctions F T B S (groupedFactors T B S C))
      →ₗ[ℂ] PiTensorProduct ℂ (fun k : Fin (B.flatten S).length =>
        (flattenedSmoothFamily F T B S C k : Type uV)) :=
  letI := T.topology
  letI := fun i => T.generalLinearTopologicalGroup (B.size i)
  (flattenCoefficientTensor B S (fun i j => (C i j : Type uV))).toLinearMap.comp
    (PiTensorProduct.map (fun i =>
      Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier) _ (m i)))

set_option maxHeartbeats 600000 in
private theorem pullbackFlattenCoefficientEquiv_eval (m : B.Levi F.Carrier) :
    letI := T.topology
    letI := T.leviTopologicalGroup B
    ∀ x, Induction.eval _ _ (pullbackFlattenCoefficientEquiv T B S C x) m =
      flattenInnerEvaluation T B S C m x := by
  let := T.topology
  let := T.leviTopologicalGroup B
  intro x
  let E := pullbackFlattenCoefficientEquiv T B S C
  suffices h : (Induction.FiniteProductTensorBijective.evalLinear
      (refinedParabolic F.Carrier B S) _ m).comp E.toLinearEquiv.toLinearMap =
      flattenInnerEvaluation T B S C m by
    exact LinearMap.congr_fun h x
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro f
  change Induction.eval _ _
      (flattenRefinedInducedEquiv T B S C
        ((refinedInductionTensor.{uF, uV} p F T N B S
          (groupedFactors T B S C)).some.val.symm (PiTensorProduct.tprod ℂ f))) m =
    flattenInnerEvaluation T B S C m (PiTensorProduct.tprod ℂ f)
  unfold flattenRefinedInducedEquiv
  erw [Induction.smoothInducedEquiv_eval]
  let σ := twist (T.refinedParabolicHalfModulus B S)
    ((RefinedInductionTensor.inducingRepresentation F T B S
      (groupedFactors T B S C)).comp (refinedLeviProjection F.Carrier B S))
  change flattenCoefficientTensor B S (fun i j => (C i j : Type uV))
      (Induction.eval (refinedParabolic F.Carrier B S) σ
        ((refinedInductionTensor.{uF, uV} p F T N B S
          (groupedFactors T B S C)).some.val.symm (PiTensorProduct.tprod ℂ f)) m) = _
  erw [(refinedInductionTensor.{uF, uV} p F T N B S
    (groupedFactors T B S C)).some.property f m]
  unfold flattenInnerEvaluation
  let e (i : Fin B.length) := Induction.FiniteProductTensorBijective.evalLinear
    ((S i).parabolic F.Carrier)
    (twist (T.parabolicHalfModulus (S i))
      ((groupedFactors T B S C i).representation.comp ((S i).leviProjection F.Carrier)))
    (m i)
  let E₀ := flattenCoefficientTensor B S (fun i j => (C i j : Type uV))
  exact congrArg E₀ (PiTensorProduct.map_tprod e f).symm

set_option maxHeartbeats 1000000 in
/-- In the flattened induced section, evaluation at `g` first evaluates the
outer section there and then evaluates all its inner functions at the identity. -/
theorem flattenProductInduction_eval :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ (f : Induction.SmoothFunctions (B.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus B)
        ((RefinedInductionTensor.externalRepresentation F T B S
          (groupedFactors T B S C)).comp (B.leviProjection F.Carrier))))
      (g : GeneralLinear N F.Carrier),
      Induction.eval ((B.flatten S).parabolic F.Carrier)
          (twist (T.parabolicHalfModulus (B.flatten S))
            ((flatLeviRepresentation T B S C).comp ((B.flatten S).leviProjection F.Carrier)))
          (flattenProductInduction T B S C f) g =
        flattenInnerEvaluation T B S C 1
          (Induction.eval (B.parabolic F.Carrier) _ f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := T.leviTopologicalGroup B
  intro f g
  let e := B.flattenBlockEquiv S
  let hs := fun a => (B.flatten_size_flattenBlockEquiv S a).symm
  have hc : ∀ i j (x : Fin ((S i).size j)),
      B.index i ((S i).index j x) =
        (B.flatten S).index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x) :=
    fun i j x => B.index_index_eq_flatten S ⟨i, j⟩ x
  have hC : IsSmooth (flatLeviRepresentation T B S C) :=
    FiniteTensor.isSmooth_external _ (fun k => (flattenedSmoothFamily F T B S C k).property)
  let E := pullbackFlattenCoefficientEquiv T B S C
  have h := orderedRefinementInductionEquiv_eval F T (B.flatten S) B S e hs hc
    (flatLeviRepresentation T B S C) hC (T.normalizedParabolicInducedEquiv B E f) g
  have hg := T.normalizedParabolicInducedEquiv_eval B E f g
  let σ := (flatLeviRepresentation T B S C).comp
    ((B.flatten S).leviRefinementEquiv B S e hs F.Carrier).symm.toMonoidHom
  let ev := fun y => Induction.eval (refinedParabolic F.Carrier B S)
    (refinedInducingRepresentation B S (T.refinedLeviHalfModulus B S) σ) y 1
  exact h.trans ((congrArg ev hg).trans (pullbackFlattenCoefficientEquiv_eval T B S C 1 _))

end Langlands.Parabolic
