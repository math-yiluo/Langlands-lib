import Langlands.Representation.Shahidi.JacquetStagesEvaluation
import Langlands.Representation.Tensor.ProductFunctionals

/-!
# Tensor functionals in induction in stages

Evaluating a flattened coefficient against the product of the inducing forms
has the same value as first evaluating each inner coefficient against its
own product form and then applying the outer product form.
-/

open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Parabolic

open GeneralLinear Geometric FiniteTensor

universe uF uV

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)

/-- Regrouping the tensor factors regroups the product of the corresponding
linear functionals. -/
theorem flattenCoefficientTensor_productFunctional
    {V : (i : Fin B.length) → Fin (S i).length → Type uV}
    [∀ i j, AddCommGroup (V i j)] [∀ i j, Module ℂ (V i j)]
    (ℓ : ∀ i j, V i j →ₗ[ℂ] ℂ)
    (x : PiTensorProduct ℂ (fun i => PiTensorProduct ℂ (V i))) :
    productFunctional (fun k => ℓ ((B.flattenBlockEquiv S).symm k).1
      ((B.flattenBlockEquiv S).symm k).2) (flattenCoefficientTensor B S V x) =
      productFunctional (fun i => productFunctional (ℓ i)) x := by
  let W := fun q : Σ i, Fin (S i).length => V q.1 q.2
  let L : ∀ q, W q →ₗ[ℂ] ℂ := fun q => ℓ q.1 q.2
  let R := sigmaRegroupLinearEquiv ℂ (fun i => Fin (S i).length) W
  let e := B.flattenBlockEquiv S
  let E := PiTensorProduct.reindex ℂ W e
  have hR : (productFunctional (fun i => productFunctional (ℓ i))).comp R.toLinearMap =
      productFunctional L := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    change productFunctional (fun i => productFunctional (ℓ i)) (R (PiTensorProduct.tprod ℂ v)) =
      productFunctional L (PiTensorProduct.tprod ℂ v)
    simp only [R, sigmaRegroupLinearEquiv_tprod, productFunctional_tprod]
    exact (Fintype.prod_sigma (fun q => L q (v q))).symm
  have hE : (productFunctional (fun k => L (e.symm k))).comp E.toLinearMap =
      productFunctional L := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    change productFunctional (fun k => L (e.symm k)) (E (PiTensorProduct.tprod ℂ v)) =
      productFunctional L (PiTensorProduct.tprod ℂ v)
    simp only [E, PiTensorProduct.reindex_tprod, productFunctional_tprod]
    exact e.symm.prod_comp (fun q => L q (v q))
  change productFunctional (fun k => L (e.symm k)) (E (R.symm x)) = _
  refine (LinearMap.congr_fun hE (R.symm x)).trans ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    using (LinearMap.congr_fun hR (R.symm x)).symm

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable (C : letI := T.topology
  ∀ i j, SmoothRep.{0, uF, uV} ℂ (GeneralLinear ((S i).size j) F.Carrier))

set_option maxHeartbeats 600000 in
/-- The product inducing functional on the flattened coefficient evaluates
each inner section at its own Levi component. -/
theorem flattenInnerEvaluation_productFunctional
    (ℓ : letI := T.topology; ∀ i j, (C i j : Type uV) →ₗ[ℂ] ℂ)
    (m : B.Levi F.Carrier) :
    letI := T.topology
    ∀ x, productFunctional (fun k => ℓ ((B.flattenBlockEquiv S).symm k).1
      ((B.flattenBlockEquiv S).symm k).2) (flattenInnerEvaluation T B S C m x) =
      productFunctional (fun i => (productFunctional (ℓ i)).comp
        (Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
          (twist (T.parabolicHalfModulus (S i))
            ((FiniteTensor.externalSmoothObject (C i)).representation.comp
              ((S i).leviProjection F.Carrier))) (m i))) x := by
  let := T.topology
  let : ∀ i, IsTopologicalGroup (GeneralLinear (B.size i) F.Carrier) :=
    fun i => T.generalLinearTopologicalGroup (B.size i)
  let ev (i : Fin B.length) : _ →ₗ[ℂ] PiTensorProduct ℂ (fun j => (C i j : Type uV)) :=
    Induction.FiniteProductTensorBijective.evalLinear ((S i).parabolic F.Carrier)
      (twist (T.parabolicHalfModulus (S i))
        ((FiniteTensor.externalSmoothObject (C i)).representation.comp
          ((S i).leviProjection F.Carrier))) (m i)
  intro x
  change productFunctional (fun k => ℓ ((B.flattenBlockEquiv S).symm k).1
      ((B.flattenBlockEquiv S).symm k).2)
    (flattenCoefficientTensor B S (fun i j => (C i j : Type uV)) (PiTensorProduct.map ev x)) =
      productFunctional (fun i => (productFunctional (ℓ i)).comp (ev i)) x
  exact (flattenCoefficientTensor_productFunctional B S ℓ (PiTensorProduct.map ev x)).trans
    (productFunctional_map (fun i => productFunctional (ℓ i)) ev x)

end Langlands.Parabolic
