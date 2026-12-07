import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTensor

/-! # Weak integration in one tensor factor -/

noncomputable section

namespace Langlands.HarmonicAnalysis.SmoothWeakIntegral

open MeasureTheory

universe uG uH uV uW uX uI

variable {G : Type uG} {H : Type uH}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {X : Type uX} [MeasurableSpace X] {μ : Measure X}

/-- Weak integration is preserved by a map that intertwines after restriction
along a continuous group homomorphism. -/
theorem HasIntegral.map_of_comp
    {ρ : Representation ℂ H V} {σ : Representation ℂ G W}
    {f : X → V} {v : V} (hf : HasIntegral ρ μ f v)
    (φ : H →* G) (hφ : Continuous φ) (A : ρ.IntertwiningMap (σ.comp φ)) :
    HasIntegral σ μ (fun x => A (f x)) (A v) := by
  intro ℓ
  have hdual : Representation.dual (σ.comp φ : Representation ℂ H W) = σ.dual.comp φ := by
    ext k ℓ' w
    simp only [Representation.dual_apply, MonoidHom.comp_apply, map_inv]
  let ℓ' : SmoothDual (σ.comp φ) := ⟨ℓ.val, by
    rw [hdual]
    exact isSmoothVector_comp φ hφ ℓ.property⟩
  exact hf (contragredientMap A ℓ')

variable {ι : Type uI}
  {U : ι → Type uV} [∀ a, AddCommGroup (U a)] [∀ a, Module ℂ (U a)]

/-- Weak integration agrees with a linear output map on all tensors if it
agrees on pure tensors. -/
theorem hasIntegral_tensor_of_tprod {ρ : Representation ℂ G W}
    (input : X → PiTensorProduct ℂ U →ₗ[ℂ] W) (output : PiTensorProduct ℂ U →ₗ[ℂ] W)
    (ht : ∀ x : ∀ a, U a, HasIntegral ρ μ (fun y => input y (PiTensorProduct.tprod ℂ x))
      (output (PiTensorProduct.tprod ℂ x))) (x : PiTensorProduct ℂ U) :
    HasIntegral ρ μ (fun y => input y x) (output x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have h := (ht x).smul c
    change HasIntegral ρ μ (fun y => c • input y (PiTensorProduct.tprod ℂ x))
      (c • output (PiTensorProduct.tprod ℂ x)) at h
    simpa only [map_smul] using h
  | add x y hx hy =>
    have h := hx.add hy
    change HasIntegral ρ μ (fun a => input a x + input a y) (output x + output y) at h
    simpa only [map_add] using h

variable [DecidableEq ι]
  {K : ι → Type uH} [∀ a, Group (K a)] [∀ a, TopologicalSpace (K a)]
  [∀ a, IsTopologicalGroup (K a)]

/-- Insertion into a pure tensor preserves the weak integral in that slot. -/
theorem HasIntegral.tprod_update (ρ : ∀ a, Representation ℂ (K a) (U a))
    (a : ι) (w : ∀ a, U a) {f : X → U a} {v : U a}
    (hf : HasIntegral (ρ a) μ f v) :
    HasIntegral (FiniteTensor.external ρ) μ
      (fun x => PiTensorProduct.tprod ℂ (Function.update w a (f x)))
      (PiTensorProduct.tprod ℂ (Function.update w a v)) := by
  let φ : K a →* ∀ b, K b := MonoidHom.mulSingle K a
  let A : (ρ a).IntertwiningMap ((FiniteTensor.external ρ).comp φ) :=
    { toLinearMap := (PiTensorProduct.tprod ℂ).toLinearMap w a
      isIntertwining' := by
        intro k
        ext z
        change PiTensorProduct.tprod ℂ (Function.update w a (ρ a k z)) =
          FiniteTensor.external ρ (φ k) (PiTensorProduct.tprod ℂ (Function.update w a z))
        rw [FiniteTensor.external_tprod]
        apply congrArg (PiTensorProduct.tprod ℂ)
        funext b
        by_cases hb : b = a
        · subst b
          simp only [Function.update_self]
          rw [show φ k a = k from Pi.mulSingle_eq_same _ _]
        · simp only [Function.update_of_ne hb]
          rw [show φ k b = 1 from Pi.mulSingle_eq_of_ne hb _, map_one, Module.End.one_apply] }
  exact hf.map_of_comp φ (continuous_mulSingle a) A

end Langlands.HarmonicAnalysis.SmoothWeakIntegral
