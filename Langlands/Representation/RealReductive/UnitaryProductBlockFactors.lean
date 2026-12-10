import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Representation.RealReductive.UnitaryBlockLieOrbital

/-!
# Signature factors of a unitary block group

A unit of the diagonal block algebra is unitary exactly when each of its
matrices preserves the signature of its block. In these coordinates the
block orbital integral uses the finite product of the factor measures.
-/

open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.Shimura
open MeasureTheory MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

private def piUnitaryEquiv {J : Type*} {A : J → Type*} [∀ j, Ring (A j)]
    [∀ j, Algebra ℝ (A j)] [∀ j, TopologicalSpace (A j)]
    (σ : ∀ j, AlgebraInvolution ℝ (A j)) : (AlgebraInvolution.pi σ).unitary ≃ₜ*
      (∀ j, (σ j).unitary) :=
  let e := ContinuousMulEquiv.piUnits (M := A)
  have he (u : (∀ j, A j)ˣ) : u ∈ (AlgebraInvolution.pi σ).unitary ↔
      ∀ j, e u j ∈ (σ j).unitary := by
    simp only [AlgebraInvolution.mem_unitary_iff]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  { toFun := fun u j => ⟨e u.val j, (he u.val).mp u.property j⟩
    invFun := fun g => ⟨e.symm fun j => (g j).val, (he _).mpr (by
      intro j
      rw [e.apply_symm_apply]
      exact (g j).property)⟩
    left_inv := fun u => Subtype.ext (e.symm_apply_apply u.val)
    right_inv := fun g => funext fun j =>
      Subtype.ext (congrFun (e.apply_symm_apply fun k => (g k).val) j)
    map_mul' := by
      intro u v
      funext j
      apply Subtype.ext
      change e (u.val * v.val) j = e u.val j * e v.val j
      rw [map_mul]
      rfl
    continuous_toFun := continuous_pi fun j =>
      (((continuous_apply j).comp e.continuous).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp
      (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))).subtype_mk _ }

variable {ι : Type*} {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

/-- The indices of the eigenvalue blocks in all factors. -/
abbrev UnitaryBlockIndex := Σ i : ι, UnitaryCluster (a i)

/-- The signature group of a single eigenvalue block, with increasing coordinates. -/
abbrev UnitaryBlockFactor (b : UnitaryBlockIndex a) :=
  signatureUnitary (unitaryClusterSize (a b.1) b.2) (unitaryClusterSignature (a b.1) (p b.1) b.2)

local notation "U" => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)
local notation "K" => UnitaryBlockIndex a
local notation "H" => UnitaryBlockFactor a p

/-- Evaluate a block group element in each signature factor. -/
def unitaryProductBlockFactorEquiv : U ≃ₜ* (∀ b : K, H b) :=
  let σ (i : ι) (c : UnitaryCluster (a i)) :=
    signatureAdjoint (unitaryClusterSize (a i) c) (unitaryClusterSignature (a i) (p i) c)
  let e := piUnitaryEquiv (fun i => AlgebraInvolution.pi (σ i))
  let f (i : ι) := piUnitaryEquiv (σ i)
  let g : (∀ i c, H ⟨i, c⟩) ≃ₜ* (∀ b : K, H b) :=
    { toFun := fun x b => x b.1 b.2
      invFun := fun x i c => x ⟨i, c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun b => (continuous_apply b.2).comp (continuous_apply b.1)
      continuous_invFun := continuous_pi fun i => continuous_pi fun c =>
        continuous_apply (⟨i, c⟩ : K) }
  e.trans (({ MulEquiv.piCongrRight fun i => (f i).toMulEquiv with
    continuous_toFun := (Homeomorph.piCongrRight fun i => (f i).toHomeomorph).continuous
    continuous_invFun := (Homeomorph.piCongrRight fun i => (f i).toHomeomorph).symm.continuous
    } : _ ≃ₜ* (∀ i c, H ⟨i, c⟩)).trans g)

@[simp]
theorem unitaryProductBlockFactorEquiv_matrix (u : U) (b : K) :
    ((unitaryProductBlockFactorEquiv a p u b).val).val = u.val.val b.1 b.2 := rfl

private local instance (b : K) : SecondCountableTopology (H b) :=
  secondCountableTopology_subgroup _

variable [Fintype ι]
  [mH : ∀ b : UnitaryBlockIndex a, MeasurableSpace (UnitaryBlockFactor a p b)]
  [bH : ∀ b : UnitaryBlockIndex a, BorelSpace (UnitaryBlockFactor a p b)]

/-- Transport the product measure of the signature factors to the block group. -/
def unitaryBlockFactorProductMeasure (μ : ∀ b : K, Measure (H b)) : Measure U :=
  (Measure.pi μ).map (unitaryProductBlockFactorEquiv a p).symm

theorem isHaarMeasure_unitaryBlockFactorProductMeasure (μ : ∀ b : K, Measure (H b))
    [∀ b, SigmaFinite (μ b)] [∀ b, (μ b).IsHaarMeasure] :
    (unitaryBlockFactorProductMeasure a p μ).IsHaarMeasure := by
  let : ∀ b : K, MeasurableMul (H b) := fun _ => inferInstance
  exact (unitaryProductBlockFactorEquiv a p).symm.isHaarMeasure_map (Measure.pi μ)

theorem isMulRightInvariant_unitaryBlockFactorProductMeasure (μ : ∀ b : K, Measure (H b))
    [∀ b, SigmaFinite (μ b)] [∀ b, (μ b).IsMulRightInvariant] :
    (unitaryBlockFactorProductMeasure a p μ).IsMulRightInvariant := by
  let : ∀ b : K, MeasurableMul (H b) := fun _ => inferInstance
  exact isMulRightInvariant_map (unitaryProductBlockFactorEquiv a p).symm (Measure.pi μ)

/-- In signature factor coordinates every orbital matrix is conjugated by its own factor. -/
theorem unitaryBlockLieOrbitalIntegral_eq_factorProductIntegral (μ : ∀ b : K, Measure (H b))
    (F : UnitaryProductBlockMatrices a → ℂ) (x : UnitaryBlockAngles a) :
    unitaryBlockLieOrbitalIntegral a (unitaryBlockFactorProductMeasure a p μ) F x =
      ∫ g : (∀ b : K, H b), F (fun i c => ((g ⟨i, c⟩)⁻¹).val.val *
        unitaryBlockAngleMatrices a x i c * (g ⟨i, c⟩).val.val) ∂Measure.pi μ := by
  let e := unitaryProductBlockFactorEquiv a p
  unfold unitaryBlockLieOrbitalIntegral unitaryBlockFactorProductMeasure
  rw [← show (e.symm.toHomeomorph.toMeasurableEquiv : (∀ b : K, H b) → U) = e.symm from rfl,
    integral_map_equiv]
  apply integral_congr_ae (Filter.Eventually.of_forall fun g => congrArg F ?_)
  funext i c
  let u := e.symm g
  have hu (v : U) : (e v ⟨i, c⟩).val.val = v.val.val i c :=
    unitaryProductBlockFactorEquiv_matrix a p v ⟨i, c⟩
  change (u⁻¹).val.val i c * unitaryBlockAngleMatrices a x i c * u.val.val i c = _
  rw [← hu u, ← hu u⁻¹, map_inv, e.apply_symm_apply]
  rfl

end

end Langlands.RealReductive
