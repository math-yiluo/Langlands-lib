import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakExpansionByJacquetMaps
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntegralReduction

/-! # The dynamic weak constant term on coefficient tensors -/

noncomputable section

universe u uV uW uI

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.HarishChandraSchwartz
open Langlands.Plancherel

namespace Langlands.Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

attribute [local instance] dynamicCasselmanIsAffine dynamicCasselmanTopology
  dynamicCasselmanT2Field dynamicCasselmanTopologicalGroup dynamicCasselmanLocallyCompact
  dynamicCasselmanNonarchimedean

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
  (π : SmoothRep.{0, u, uV} ℂ (RationalPoint F G.X)) (hπ : π.IsAdmissible)

set_option hygiene false in
local notation "f[" w "]" => ((coefficientTensorMap π w : LocallyConstant (RationalPoint F G.X) ℂ) :
  RationalPoint F G.X → ℂ)
set_option hygiene false in
local notation "D" => dynamicCasselmanPairingData χ t ht
set_option hygiene false in
local notation "δ" => dynamicParabolicModulus χ
set_option hygiene false in
local notation "R" => normalizedActionOfModulus π.representation (unipotentPoints χ)
  (dynamicLeviPoints χ) (dynamicLeviPoints_le_normalizer_radical χ) δ
set_option hygiene false in
local notation "L" => characterTwistedAction (smoothContragredient π.representation)
  (unipotentPoints (Dynamic.inverseCocharacter χ)) (dynamicLeviPoints χ)
  (dynamicLeviPoints_le_normalizer_oppositeRadical χ) (inverseHalfCharacter δ)⁻¹
set_option hygiene false in
local notation "j" => dynamicContractingHom χ t
set_option hygiene false in
local notation "hj" => dynamicContractingHom_mem_center χ t

include ht hπ in
private theorem hasDynamicConstantTerm_coefficientTensor (w : CoefficientTensor π) :
    HasDynamicConstantTerm χ t f[w] := by
  have hw : f[w] ∈ coefficientFunctionSpace π := by
    rw [coefficientFunctionSpace_eq_map]
    exact ⟨coefficientTensorMap π w, ⟨w, rfl⟩, rfl⟩
  exact (dynamicConstantTerm_spec χ t ht π.representation hπ hw).1

/-- The actual dynamic constant term followed by the cyclic unitary
projection, on all algebraic smooth coefficient tensors. -/
def dynamicWeakCoefficientTensor : CoefficientTensor π →ₗ[ℂ] (dynamicLeviPoints χ → ℂ) where
  toFun w := weakPart j (dynamicConstantTerm χ t f[w])
  map_add' v w := by
    have hv := hasDynamicConstantTerm_coefficientTensor χ t ht π hπ v
    have hw := hasDynamicConstantTerm_coefficientTensor χ t ht π hπ w
    change weakPart j (dynamicConstantTerm χ t f[v + w]) = _
    rw [map_add]
    change weakPart j (dynamicConstantTerm χ t (f[v] + f[w])) = _
    rw [dynamicConstantTerm_add χ t hv hw, weakPart_add_of_mem _
      (mem_sup_of_isRightFinite j (hv.isRightFinite χ t))
      (mem_sup_of_isRightFinite j (hw.isRightFinite χ t))]
  map_smul' c w := by
    have hw := hasDynamicConstantTerm_coefficientTensor χ t ht π hπ w
    change weakPart j (dynamicConstantTerm χ t f[c • w]) = _
    rw [map_smul]
    change weakPart j (dynamicConstantTerm χ t (c • f[w])) = _
    rw [dynamicConstantTerm_smul χ t hw, weakPart_smul_of_mem _
      (mem_sup_of_isRightFinite j (hw.isRightFinite χ t))]
    rfl

@[simp]
theorem dynamicWeakCoefficientTensor_tmul (v : π) (ℓ : SmoothDual π.representation) :
    dynamicWeakCoefficientTensor χ t ht π hπ (v ⊗ₜ[ℂ] ℓ) = dynamicWeakCoefficient χ t π v ℓ := rfl

variable {Branch : Type uI} [Fintype Branch] (A : Branch → SmoothRep.{0, u, uW} ℂ (dynamicLeviPoints χ))
  (α : ∀ s, (R).IntertwiningMap (A s).representation)
  (β : ∀ s, (L).IntertwiningMap (smoothContragredient (A s).representation))
  (gamma : ℂ)

/-- The ordinary and opposite Jacquet evaluations on one branch, acting
linearly on the corresponding ambient coefficient tensor. -/
def dynamicJacquetBranchTensor (s : Branch) : CoefficientTensor π →ₗ[ℂ] CoefficientTensor (A s) :=
  TensorProduct.map ((α s).toLinearMap.comp (mk π.representation (D).Nbar))
    ((β s).toLinearMap.comp (mk (smoothContragredient π.representation) (D).N))

set_option hygiene false in
local notation "B[" s "]" => dynamicJacquetBranchTensor χ t ht π A α β s

include hπ in
set_option maxHeartbeats 2400000 in
/-- The regular-point weak expansion on the actual algebraic tensor space.
The normalized tests determine the branch coefficients on pure tensors, and
linearity extends the identity to every inducing coefficient. -/
theorem dynamicWeakCoefficientTensor_eq_sum_of_JacquetMaps
    (hA : ∀ s, (A s).IsAdmissible) (hirr : ∀ s, (A s).IsIrreducible)
    (hne : ∀ s s', s ≠ s' → IsEmpty ((A s).representation.Equiv (A s').representation))
    (ψ : Branch → Multiplicative ℤ →* ℂˣ) (hψ : ∀ s n, ‖(ψ s n : ℂ)‖ = 1)
    (hscalar : ∀ s n x, (A s).representation (j n) x = (ψ s n : ℂ) • x)
    (hα : ∀ s, α s ≠ 0) (hβ : ∀ s, β s ≠ 0) (hγ : gamma ≠ 0)
    (hlen : Module.length (MonoidAlgebra ℂ (dynamicLeviPoints χ))
      (unitaryWeightPart j hj R).toRepresentation.asModule ≤ Fintype.card Branch)
    (htest : ∀ s, ∃ ℓ : SmoothDual π.representation,
      β s (mk (smoothContragredient π.representation) (D).N ℓ) ≠ 0 ∧
      ∀ v m, dynamicWeakCoefficient χ t π v ℓ m =
        gamma⁻¹ * coefficientTensorMap (A s) (B[s] (v ⊗ₜ[ℂ] ℓ)) m)
    (w : CoefficientTensor π) (m : dynamicLeviPoints χ) :
    dynamicWeakCoefficientTensor χ t ht π hπ w m =
      ∑ s, gamma⁻¹ * coefficientTensorMap (A s) (B[s] w) m := by
  let E (s : Branch) : CoefficientTensor π →ₗ[ℂ] (dynamicLeviPoints χ → ℂ) :=
    gamma⁻¹ • ((LocallyConstant.coeFnₗ ℂ).comp ((coefficientTensorMap (A s)).comp B[s]))
  have he (v : CoefficientTensor π) (x : dynamicLeviPoints χ) :
      (∑ s, E s) v x = ∑ s, gamma⁻¹ * coefficientTensorMap (A s) (B[s] v) x := by
    simp only [LinearMap.sum_apply, Finset.sum_apply]
    rfl
  have H : dynamicWeakCoefficientTensor χ t ht π hπ = ∑ s, E s := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro ℓ
    funext x
    change dynamicWeakCoefficientTensor χ t ht π hπ (v ⊗ₜ[ℂ] ℓ) x =
      (∑ s, E s) (v ⊗ₜ[ℂ] ℓ) x
    rw [he, dynamicWeakCoefficientTensor_tmul]
    exact dynamicWeakCoefficient_eq_sum_of_JacquetMaps χ t ht π hπ
      (fun s => (A s).representation) α β gamma hA hirr hne ψ hψ hscalar hα hβ hγ hlen htest v ℓ x
  rw [H, he]

end Langlands.Jacquet
