import Langlands.Representation.Archimedean.RelativeCohomologyTrivialTensor
import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientCohomology

/-! # Trace comparisons for relative cohomology with a multiplicity tensor factor -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open scoped TensorProduct

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Trace

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (pair : HarishChandraPair K L)
  {κ : Representation ℂ K V} {δ : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {κ' : Representation ℂ K W} {δ' : L →ₗ⁅ℂ⁆ Module.End ℂ W}
  (f : coefficientIntertwiners κ δ κ' δ') (T : coefficientIntertwiners κ δ κ δ)
  (T' : coefficientIntertwiners κ' δ' κ' δ')
  (h : coefficientIntertwinersComp T f = coefficientIntertwinersComp f T')
  (i : ℕ) (hf : Function.Bijective (pair.cohomologyMap f i))

include h hf in
/-- Intertwined endomorphisms have equal traces if the comparison on relative
cohomology is bijective. -/
theorem trace_cohomologyMap_eq_of_intertwines :
    LinearMap.trace ℂ _ (pair.cohomologyMap T i) =
      LinearMap.trace ℂ _ (pair.cohomologyMap T' i) := by
  let e := LinearEquiv.ofBijective (pair.cohomologyMap f i) hf
  have he : (pair.cohomologyMap f i).comp (pair.cohomologyMap T i) =
      (pair.cohomologyMap T' i).comp (pair.cohomologyMap f i) := by
    rw [← pair.cohomologyMap_comp, ← pair.cohomologyMap_comp, h]
  have hconj : pair.cohomologyMap T' i = e.conj (pair.cohomologyMap T i) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change (pair.cohomologyMap T' i) (e x) = e ((pair.cohomologyMap T i) (e.symm (e x)))
    rw [e.symm_apply_apply]
    exact (LinearMap.congr_fun he x).symm
  rw [hconj, LinearMap.trace_conj']

end Trace

section Tensor

variable {K L V E M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
  (pair : HarishChandraPair K L)
  (κ : Representation ℂ K V) (δ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (κE : Representation ℂ K E) (δE : L →ₗ⁅ℂ⁆ Module.End ℂ E)

local notation "ε" => Representation.trivial ℂ K M
local notation "η" => (0 : L →ₗ⁅ℂ⁆ Module.End ℂ M)

private def interchangeFactors : (V ⊗[ℂ] M) ⊗[ℂ] E ≃ₗ[ℂ] (V ⊗[ℂ] E) ⊗[ℂ] M :=
  (TensorProduct.assoc ℂ V M E).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ V) (TensorProduct.comm ℂ M E)).trans
      (TensorProduct.assoc ℂ V E M).symm)

@[simp]
private theorem interchangeFactors_tmul (v : V) (m : M) (e : E) :
    (interchangeFactors (V := V) (M := M) (E := E)) ((v ⊗ₜ m) ⊗ₜ e) = (v ⊗ₜ e) ⊗ₜ m := by
  simp [interchangeFactors]

private theorem tensorThree_ext {B : Type*} [AddCommGroup B] [Module ℂ B]
    {f g : (V ⊗[ℂ] M) ⊗[ℂ] E →ₗ[ℂ] B}
    (h : ∀ (v : V) (m : M) (e : E), f ((v ⊗ₜ m) ⊗ₜ e) = g ((v ⊗ₜ m) ⊗ₜ e)) :
    f = g := by
  apply TensorProduct.ext'
  intro u e
  induction u using TensorProduct.inductionOn with
  | tmul v m => exact h v m e
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

local notation "κ₀" => Representation.tprod (Representation.tprod κ ε) κE
local notation "δ₀" => lieTensorRepresentation (lieTensorRepresentation δ η) δE
local notation "κ₁" => Representation.tprod (Representation.tprod κ κE) ε
local notation "δ₁" => lieTensorRepresentation (lieTensorRepresentation δ δE) η

private def interchangeCoefficientFactors : coefficientIntertwiners κ₀ δ₀ κ₁ δ₁ := by
  let e := interchangeFactors (V := V) (M := M) (E := E)
  refine ⟨e.toLinearMap, mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩
  · intro k
    refine LinearMap.congr_fun (f := e.toLinearMap.comp (κ₀ k)) (g := (κ₁ k).comp e.toLinearMap) ?_
    apply tensorThree_ext
    intro v m b
    simp [e, Representation.tprod_apply]
  · intro X
    refine LinearMap.congr_fun (f := e.toLinearMap.comp (δ₀ X)) (g := (δ₁ X).comp e.toLinearMap) ?_
    apply tensorThree_ext
    intro v m b
    simp [e, TensorProduct.add_tmul]

variable [Module.Finite ℂ M] (t : M →ₗ[ℂ] M) (i : ℕ)
  [Module.Finite ℂ (pair.tensorCohomology κ δ κE δE i)]

/-- A Hecke endomorphism acting on a finite trivial factor contributes its trace
times the relative cohomology dimension, with the coefficient in the last tensor position. -/
theorem trace_cohomologyMap_trivialMiddleTensor :
    LinearMap.trace ℂ _
      (pair.cohomologyMap
        (tensorRightCoefficientIntertwiners κE δE (trivialTensorCoefficientEnd κ δ t)) i) =
      (Module.finrank ℂ (pair.tensorCohomology κ δ κE δE i) : ℂ) * LinearMap.trace ℂ M t := by
  let f := interchangeCoefficientFactors (M := M) κ δ κE δE
  let T := tensorRightCoefficientIntertwiners κE δE (trivialTensorCoefficientEnd κ δ t)
  let T' := trivialTensorCoefficientEnd (Representation.tprod κ κE) (lieTensorRepresentation δ δE) t
  have hf : Function.Bijective f.val := (interchangeFactors (V := V) (M := M) (E := E)).bijective
  have h : coefficientIntertwinersComp T f = coefficientIntertwinersComp f T' := by
    apply Subtype.ext
    apply tensorThree_ext
    intro v m b
    simp [T, T', f, interchangeCoefficientFactors, coefficientIntertwinersComp,
      trivialTensorCoefficientEnd, LinearMap.lTensor_tmul]
  exact (trace_cohomologyMap_eq_of_intertwines pair f T T' h i
    (pair.cohomologyEquivOfBijective f hf i).bijective).trans
      (trace_cohomologyMap_trivialTensor (Representation.tprod κ κE)
        (lieTensorRepresentation δ δE) pair i t)

section Comparison

variable {A N : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup N] [Module ℂ N]
  {κA : Representation ℂ K A} {δA : L →ₗ⁅ℂ⁆ Module.End ℂ A}
  {κN : Representation ℂ K N} {δN : L →ₗ⁅ℂ⁆ Module.End ℂ N}
  (f : coefficientIntertwiners κA δA κN δN) (T : coefficientIntertwiners κA δA κA δA)
  (e : V ⊗[ℂ] M ≃ₗ[ℂ] N)
  (hK : ∀ k v, e (Representation.tprod κ (Representation.trivial ℂ K M) k v) = κN k (e v))
  (hL : ∀ X v, e (lieTensorRepresentation δ (0 : L →ₗ⁅ℂ⁆ Module.End ℂ M) X v) = δN X (e v))
  (hf : Function.Bijective (pair.cohomologyMap (tensorRightCoefficientIntertwiners κE δE f) i))
  (hT : ∀ a, f.val (T.val a) = e (t.lTensor V (e.symm (f.val a))))

include hK hL hf hT in
/-- Compare the trace with the multiplicity trace when a cohomology comparison
intertwines the given endomorphism with one acting on a finite trivial factor. -/
theorem trace_tensorCohomology_of_multiplicity_comparison :
    LinearMap.trace ℂ _ (pair.cohomologyMap (tensorRightCoefficientIntertwiners κE δE T) i) =
      (Module.finrank ℂ (pair.tensorCohomology κ δ κE δE i) : ℂ) * LinearMap.trace ℂ M t := by
  let g : coefficientIntertwiners κN δN (Representation.tprod κ ε) (lieTensorRepresentation δ η) :=
    ⟨e.symm.toLinearMap, mem_coefficientIntertwiners.mpr ⟨fun k x => e.injective (by
      simp only [LinearEquiv.coe_coe, e.apply_symm_apply, hK]), fun X x => e.injective (by
      simp only [LinearEquiv.coe_coe, e.apply_symm_apply, hL])⟩⟩
  let ft := tensorRightCoefficientIntertwiners κE δE f
  let gt := tensorRightCoefficientIntertwiners κE δE g
  let Tt := tensorRightCoefficientIntertwiners κE δE T
  let Tm := tensorRightCoefficientIntertwiners κE δE (trivialTensorCoefficientEnd κ δ t)
  let F := coefficientIntertwinersComp ft gt
  have hg : Function.Bijective gt.val := (e.symm.rTensor E).bijective
  have hF : Function.Bijective (pair.cohomologyMap F i) := by
    change Function.Bijective (pair.cohomologyMap (coefficientIntertwinersComp ft gt) i)
    rw [pair.cohomologyMap_comp]
    exact (pair.cohomologyEquivOfBijective gt hg i).bijective.comp hf
  have hcomp : coefficientIntertwinersComp Tt F = coefficientIntertwinersComp F Tm := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro a b
    change e.symm (f.val (T.val a)) ⊗ₜ b = t.lTensor V (e.symm (f.val a)) ⊗ₜ b
    rw [hT, e.symm_apply_apply]
  exact (trace_cohomologyMap_eq_of_intertwines pair F Tt Tm hcomp i hF).trans
    (trace_cohomologyMap_trivialMiddleTensor pair κ δ κE δE t i)

end Comparison

end Tensor

end Langlands.Archimedean.HarishChandraPair
