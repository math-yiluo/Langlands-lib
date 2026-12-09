import Langlands.Representation.Parabolic.OrderedRefinementTensorInduction
import Langlands.Representation.Induction.BlockEquivalence
import Langlands.Representation.Tensor.ProductFunctionals

/-!
# Evaluation of ordered induction in stages

An outer section evaluated at a group element gives a tensor of inner
sections. Evaluating these at the entries of a Levi element computes
the flattened section at the corresponding left translate.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Parabolic

open GeneralLinear Geometric FiniteTensor
open scoped BigOperators

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
  {N : ℕ} (B D : BlockShape N) (S : BlockRefinement D)
  (e : ((j : Fin D.length) × Fin (S j).length) ≃ Fin B.length)
  (hs : ∀ a, (S a.1).size a.2 = B.size (e a))
  (σ : letI := T.topology; ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))

private abbrev factors := orderedRefinementTensorFactors F T B D S e hs σ

private abbrev factor (i : Fin D.length) (j : Fin (S i).length) :
    letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size j) F.Carrier) :=
  (hs ⟨i, j⟩).symm ▸ σ (e ⟨i, j⟩)

private abbrev externalSections :=
  RefinedInductionTensor.externalRepresentation F T D S (factors F T B D S e hs σ)

private abbrev flatLevi :=
  letI := T.topology
  B.blockTensor (fun i => (σ i).representation)

private abbrev flatInducing :=
  letI := T.topology
  twist (T.parabolicHalfModulus B) ((flatLevi F T B σ).comp (B.leviProjection F.Carrier))

private abbrev outerInducing :=
  letI := T.topology
  twist (T.parabolicHalfModulus D)
    ((externalSections F T B D S e hs σ).comp (D.leviProjection F.Carrier))

variable (hc : ∀ i j x, D.index i ((S i).index j x) =
  B.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) x))

/-- Evaluate the actual induced block at the corresponding Levi entry. -/
abbrev orderedRefinementInnerEval (m : D.Levi F.Carrier) (i : Fin D.length) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup (D.size i)
  Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
    (twist (T.parabolicHalfModulus (S i))
      (((factors F T B D S e hs σ) i).representation.comp ((S i).leviProjection F.Carrier)))
    (m i)

private abbrev pullbackFlatLevi :=
  letI := T.topology
  (flatLevi F T B σ).comp (B.leviRefinementEquiv D S e hs F.Carrier).symm.toMonoidHom

private def refinedTensorEquiv :
    letI := T.topology
    (T.normalizedRefinedInduced D S (pullbackFlatLevi F T B D S e hs σ)).Equiv
      (RefinedInductionTensor.refinedRepresentation F T D S (factors F T B D S e hs σ)) :=
  letI := T.topology
  letI := T.leviTopologicalGroup D
  let E := glRefinementEquiv F T B D S e hs σ
  Induction.smoothInducedEquiv (refinedParabolic F.Carrier D S)
    (twistEquiv (T.refinedParabolicHalfModulus D S)
      (Representation.Equiv.mk E.toLinearEquiv
        (fun q => E.isIntertwining' (refinedLeviProjection F.Carrier D S q))))

private def combineInnerSections :
    letI := T.topology
    (externalSections F T B D S e hs σ).Equiv
      (T.normalizedRefinedInduced D S (pullbackFlatLevi F T B D S e hs σ)) :=
  letI := T.topology
  ((refinedInductionTensor.{uF, uV} p F T N D S
    (factors F T B D S e hs σ)).some.val).symm.trans
      (refinedTensorEquiv F T B D S e hs σ).symm

set_option maxHeartbeats 800000 in
private theorem combineInnerSections_eval (m : D.Levi F.Carrier) :
    letI := T.topology
    letI := T.leviTopologicalGroup D
    ∀ x, Induction.eval _ _ (combineInnerSections F T B D S e hs σ x) m =
      (glRefinementLinearEquiv F T B D S e hs σ).symm
        (PiTensorProduct.map (orderedRefinementInnerEval F T B D S e hs σ m) x) := by
  let := T.topology
  let := T.leviTopologicalGroup D
  intro x
  let E := combineInnerSections F T B D S e hs σ
  let R := glRefinementLinearEquiv F T B D S e hs σ
  let ev := orderedRefinementInnerEval F T B D S e hs σ m
  suffices h : (Induction.FiniteProductTensorBijective.evalLinear
      (refinedParabolic F.Carrier D S) _ m).comp E.toLinearEquiv.toLinearMap =
      R.symm.toLinearMap.comp (PiTensorProduct.map ev) by
    exact LinearMap.congr_fun h x
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  let A := factors F T B D S e hs σ
  let ψ := (refinedInductionTensor.{uF, uV} p F T N D S A).some
  change Induction.eval _ _ ((refinedTensorEquiv F T B D S e hs σ).symm
    (ψ.val.symm (PiTensorProduct.tprod ℂ v))) m =
      R.symm (PiTensorProduct.map ev (PiTensorProduct.tprod ℂ v))
  let ρ := twist (T.refinedParabolicHalfModulus D S)
    ((RefinedInductionTensor.inducingRepresentation F T D S A).comp
      (refinedLeviProjection F.Carrier D S))
  change R.symm (Induction.eval (refinedParabolic F.Carrier D S) ρ
    (ψ.val.symm (PiTensorProduct.tprod ℂ v)) m) = _
  erw [ψ.property v m]
  exact congrArg R.symm (PiTensorProduct.map_tprod ev v).symm

/-- The nested-to-flat comparison with the coefficient equivalence
given by the ordered refinement. -/
def orderedNestedToFlat :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    (T.normalizedParabolicInduced D (externalSections F T B D S e hs σ)).Equiv
      (T.normalizedProductInduced B (fun i => (σ i).representation)) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  (T.normalizedParabolicInducedEquiv D (combineInnerSections F T B D S e hs σ)).trans
    (orderedRefinementInductionEquiv F T B D S e hs hc (flatLevi F T B σ)
      (isSmooth_external _ (fun i => (σ i).property)))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- Evaluation under ordered regrouping, using the actual inner sections and
the actual linear equivalence of coefficient tensors. -/
theorem orderedNestedToFlat_eval
    (m : D.Levi F.Carrier) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ f : Induction.SmoothFunctions (D.parabolic F.Carrier) (outerInducing F T B D S e hs σ),
      Induction.eval (B.parabolic F.Carrier) (flatInducing F T B σ)
        (orderedNestedToFlat F T B D S e hs σ hc f)
        (D.leviEmbedding F.Carrier m * g) =
      ((T.leviHalfModulus D m : ℂˣ) : ℂ) •
        (glRefinementLinearEquiv F T B D S e hs σ).symm
          (PiTensorProduct.map (orderedRefinementInnerEval F T B D S e hs σ m)
            (Induction.eval (D.parabolic F.Carrier) (outerInducing F T B D S e hs σ) f g)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := T.leviTopologicalGroup D
  intro f
  let E := combineInnerSections F T B D S e hs σ
  let hσ : IsSmooth (flatLevi F T B σ) :=
    isSmooth_external _ (fun i => (σ i).property)
  let E' := orderedRefinementInductionEquiv F T B D S e hs hc (flatLevi F T B σ) hσ
  let f' := T.normalizedParabolicInducedEquiv D E f
  let z := Induction.eval (B.parabolic F.Carrier) (flatInducing F T B σ)
    (E' f') (D.leviEmbedding F.Carrier m * g)
  let δ : ℂ := T.leviHalfModulus D m
  let σL := pullbackFlatLevi F T B D S e hs σ
  let ι := twist (T.refinedParabolicHalfModulus D S)
    (σL.comp (refinedLeviProjection F.Carrier D S))
  let ρ := twist (T.parabolicHalfModulus D)
    ((T.normalizedRefinedInduced D S σL).comp (D.leviProjection F.Carrier))
  let evalStages (y : Induction.SmoothFunctions (D.parabolic F.Carrier) ρ) :=
    Induction.eval (refinedParabolic F.Carrier D S) ι
      (Induction.eval (D.parabolic F.Carrier) ρ y g) m
  have h : evalStages (E'.symm (E' f')) = δ⁻¹ • z :=
    orderedRefinementInductionEquiv_symm_eval F T B D S e hs hc
      (flatLevi F T B σ) hσ (E' f') g m
  have hcalc := (congrArg evalStages (E'.symm_apply_apply f')).symm.trans h
  have hE := combineInnerSections_eval F T B D S e hs σ m
    (Induction.eval (D.parabolic F.Carrier) (outerInducing F T B D S e hs σ) f g)
  change evalStages f' = _ at hE
  change z = _
  exact (smul_inv_smul₀ (Units.ne_zero (T.leviHalfModulus D m)) z).symm.trans
    (congrArg (fun w => δ • w) (hcalc.symm.trans hE))

set_option maxHeartbeats 600000 in
/-- Identify an actual induced block by equivalences of its ordered factors. -/
def orderedRefinementInducedBlockEquiv (i : Fin D.length)
    {V : Fin (S i).length → Type uV} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ (GeneralLinear ((S i).size j) F.Carrier) (V j))
    (E : letI := T.topology; ∀ j, (ρ j).Equiv ((factor F T B D S e hs σ i j).representation)) :
    letI := T.topology
    (T.normalizedProductInduced (S i) ρ).Equiv
      (RefinedInductionTensor.blockRepresentations F T D S (factors F T B D S e hs σ) i) :=
  letI := T.topology
  T.normalizedProductInducedEquiv (S i) (V := V)
    (W := fun j => (factor F T B D S e hs σ i j : Type uV))
    (σ := ρ) (τ := fun j => (factor F T B D S e hs σ i j).representation) E

/-- The form on an inner factor is transported from its ordered flat label. -/
def orderedRefinementFactorForm
    (ℓ : letI := T.topology; ∀ i, (σ i : Type uV) →ₗ[ℂ] ℂ)
    (i : Fin D.length) (j : Fin (S i).length) :
    letI := T.topology
    (factor F T B D S e hs σ i j : Type uV) →ₗ[ℂ] ℂ :=
  letI := T.topology
  (ℓ (e ⟨i, j⟩)).comp
    (rankCastLinearEquiv F T (hs ⟨i, j⟩) (σ (e ⟨i, j⟩))).symm.toLinearMap

set_option maxHeartbeats 600000 in
/-- The ordered regrouping of coefficient tensors carries the flat product
functional to the iterated product of the transported forms. -/
theorem glRefinementLinearEquiv_symm_productFunctional
    (ℓ : letI := T.topology; ∀ i, (σ i : Type uV) →ₗ[ℂ] ℂ) :
    letI := T.topology
    ∀ x, productFunctional ℓ ((glRefinementLinearEquiv F T B D S e hs σ).symm x) =
      productFunctional (fun i => productFunctional
        (orderedRefinementFactorForm F T B D S e hs σ ℓ i)) x := by
  let := T.topology
  let E := glRefinementLinearEquiv F T B D S e hs σ
  let L := productFunctional (fun i => productFunctional
    (orderedRefinementFactorForm F T B D S e hs σ ℓ i))
  have h : L.comp E.toLinearMap = productFunctional ℓ := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    change L (E (PiTensorProduct.tprod ℂ v)) = productFunctional ℓ (PiTensorProduct.tprod ℂ v)
    rw [show E (PiTensorProduct.tprod ℂ v) = _ from
      glRefinementLinearEquiv_tprod F T B D S e hs σ v]
    simp only [L, productFunctional_tprod, orderedRefinementFactorForm, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact (Fintype.prod_sigma (fun q => ℓ (e q) (v (e q)))).symm.trans
      (e.prod_comp (fun i => ℓ i (v i)))
  intro x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    using (LinearMap.congr_fun h (E.symm x)).symm

set_option maxHeartbeats 800000 in
/-- The scalar evaluation of an ordered flattened section at a Levi translate
is the outer product of the evaluated inner forms, times the outer half-modulus. -/
theorem orderedNestedToFlat_productFunctional_eval
    (ℓ : letI := T.topology; ∀ i, (σ i : Type uV) →ₗ[ℂ] ℂ)
    (m : D.Levi F.Carrier) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ f : Induction.SmoothFunctions (D.parabolic F.Carrier) (outerInducing F T B D S e hs σ),
      productFunctional ℓ (Induction.eval (B.parabolic F.Carrier) (flatInducing F T B σ)
        (orderedNestedToFlat F T B D S e hs σ hc f) (D.leviEmbedding F.Carrier m * g)) =
      (T.leviHalfModulus D m : ℂ) * productFunctional (fun i =>
        (productFunctional (orderedRefinementFactorForm F T B D S e hs σ ℓ i)).comp
          (orderedRefinementInnerEval F T B D S e hs σ m i))
        (Induction.eval (D.parabolic F.Carrier) (outerInducing F T B D S e hs σ) f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro f
  let ev := orderedRefinementInnerEval F T B D S e hs σ m
  let x := Induction.eval (D.parabolic F.Carrier) (outerInducing F T B D S e hs σ) f g
  let L := fun i => productFunctional (orderedRefinementFactorForm F T B D S e hs σ ℓ i)
  let δ : ℂ := T.leviHalfModulus D m
  refine (congrArg (productFunctional ℓ)
    (orderedNestedToFlat_eval F T B D S e hs σ hc m g f)).trans ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (δ * ·)
    ((glRefinementLinearEquiv_symm_productFunctional F T B D S e hs σ ℓ
      (PiTensorProduct.map ev x)).trans (productFunctional_map L ev x))

end Langlands.Parabolic
