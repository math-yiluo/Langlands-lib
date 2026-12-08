import Langlands.Representation.NormalizedIntertwining.RefinementStagesEvaluation

/-! # Evaluation of induction in stages on nested Jacquet points

Evaluation at a Levi translate evaluates the inner sections at the
corresponding Levi entries. The outer half-modulus is the only scalar
introduced by this operation. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Parabolic

open GeneralLinear Geometric
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
variable (C : letI := T.topology
  ∀ i j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size j) F.Carrier))

private abbrev innerFactors : RefinedInductionTensor.Factors.{uF, uV} F T B S :=
  letI := T.topology
  fun i => FiniteTensor.externalSmoothObject (C i)

private abbrev innerRepresentations :=
  RefinedInductionTensor.blockRepresentations F T B S (innerFactors T B S C)

private abbrev outerInducing :=
  letI := T.topology
  twist (T.parabolicHalfModulus B)
    ((B.blockTensor (innerRepresentations T B S C)).comp (B.leviProjection F.Carrier))

set_option maxHeartbeats 600000 in
/-- Right translation by a Levi element moves the inner evaluations at the
identity to the entries of that element. -/
theorem flattenInnerEvaluation_external (m : B.Levi F.Carrier) :
    letI := T.topology
    ∀ x, flattenInnerEvaluation T B S C 1
      (B.blockTensor (innerRepresentations T B S C) m x) =
        flattenInnerEvaluation T B S C m x := by
  let := T.topology
  let : ∀ i, IsTopologicalGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup (B.size i)
  intro x
  let E := flattenCoefficientTensor B S (fun i j => (C i j : Type uV))
  let ev (g : B.Levi F.Carrier) (i : Fin B.length) :=
    Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
      (twist (T.parabolicHalfModulus (S i))
        (((innerFactors T B S C) i).representation.comp ((S i).leviProjection F.Carrier)))
      (g i)
  have he (g : B.Levi F.Carrier) :
      flattenInnerEvaluation T B S C g = E.toLinearMap.comp (PiTensorProduct.map (ev g)) := rfl
  have h : (flattenInnerEvaluation T B S C 1).comp (B.blockTensor (innerRepresentations T B S C) m) =
      flattenInnerEvaluation T B S C m := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    change flattenInnerEvaluation T B S C 1
        (B.blockTensor (innerRepresentations T B S C) m (PiTensorProduct.tprod ℂ f)) =
      flattenInnerEvaluation T B S C m (PiTensorProduct.tprod ℂ f)
    rw [show B.blockTensor (innerRepresentations T B S C) =
      FiniteTensor.external (innerRepresentations T B S C) from rfl, FiniteTensor.external_tprod,
      he, he]
    change E (PiTensorProduct.map (ev 1)
        (PiTensorProduct.tprod ℂ (fun i => (innerRepresentations T B S C i) (m i) (f i)))) =
      E (PiTensorProduct.map (ev m) (PiTensorProduct.tprod ℂ f))
    rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
    apply congrArg (fun z => E (PiTensorProduct.tprod ℂ z))
    funext i
    change Induction.eval ((S i).parabolic F.Carrier) _ (f i) (1 * m i) =
      Induction.eval ((S i).parabolic F.Carrier) _ (f i) (m i)
    rw [one_mul]
  exact LinearMap.congr_fun h x

set_option maxHeartbeats 900000 in
/-- The value of the flattened section at a parabolic translate equals the
outer half-modulus times its inner evaluations at the Levi projection. -/
theorem flattenProductInduction_eval_parabolic (q : B.parabolic F.Carrier) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    ∀ (f : Induction.SmoothFunctions (B.parabolic F.Carrier) (outerInducing T B S C))
        (g : GeneralLinear N F.Carrier),
      Induction.eval ((B.flatten S).parabolic F.Carrier) _ (flattenProductInduction T B S C f)
          ((q : GeneralLinear N F.Carrier) * g) =
        ((NNReal.sqrt (T.leviModulus B (B.leviProjection F.Carrier q) : ℝ≥0) : ℝ) : ℂ) •
          flattenInnerEvaluation T B S C (B.leviProjection F.Carrier q)
            (Induction.eval (B.parabolic F.Carrier) (outerInducing T B S C) f g) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  intro f g
  refine (flattenProductInduction_eval T B S C f ((q : GeneralLinear N F.Carrier) * g)).trans ?_
  let e := flattenInnerEvaluation T B S C 1
  have hcov := T.normalizedProductInduced_covariant B (innerRepresentations T B S C) f q g
  refine (congrArg e hcov).trans ?_
  rw [map_smul, flattenInnerEvaluation_external]

end Langlands.Parabolic
