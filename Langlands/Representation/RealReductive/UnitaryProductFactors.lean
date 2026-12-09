import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm

/-!
# Factorwise coordinates for product unitary groups

The units of the matrix product are the product of the matrix units.
The signature conditions and conjugation are componentwise in these
coordinates.
-/

open Langlands.Shimura MeasureTheory

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} {n : ℕ} (p : ι → ℕ)

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "U" i:max => signatureUnitary n (p i)

/-- Evaluate product matrix units in each signature factor. -/
def unitaryProductFactorEquiv : G ≃ₜ* (∀ i, U i) :=
  let e := ContinuousMulEquiv.piUnits (M := fun _ : ι => Matrix (Fin n) (Fin n) ℂ)
  let project (g : G) (i : ι) : U i :=
    ⟨e g.val i, (mem_productUnitaryGroup_iff p g.val).mp g.property i⟩
  let assemble (g : ∀ i, U i) : G :=
    ⟨e.symm fun i => (g i).val, (mem_productUnitaryGroup_iff p _).mpr (by
      intro i
      change e (e.symm fun j => (g j).val) i ∈ U i
      rw [e.apply_symm_apply]
      exact (g i).property)⟩
  { toFun := project
    invFun := assemble
    left_inv := fun g => Subtype.ext (e.symm_apply_apply g.val)
    right_inv := fun g => funext fun i =>
      Subtype.ext (congrFun (e.apply_symm_apply fun j => (g j).val) i)
    map_mul' := by
      intro g h
      funext i
      apply Subtype.ext
      change e (g.val * h.val) i = e g.val i * e h.val i
      rw [map_mul]
      rfl
    continuous_toFun := continuous_pi fun i =>
      (((continuous_apply i).comp e.continuous).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _ }

@[simp]
theorem unitaryProductFactorEquiv_matrix (g : G) (i : ι) :
    ((unitaryProductFactorEquiv p g i).val : Matrix (Fin n) (Fin n) ℂ) =
      unitaryMatrices ι n p g i := rfl

section Singleton

variable [Unique ι]

/-- For a singleton index type, evaluate the product at its unique index. -/
def unitarySingleFactorEquiv : G ≃ₜ* U default :=
  (unitaryProductFactorEquiv p).trans
    { MulEquiv.piUnique (fun i => U i) with
      continuous_toFun := (Homeomorph.piUnique fun i => U i).continuous
      continuous_invFun := (Homeomorph.piUnique fun i => U i).symm.continuous }

@[simp]
theorem unitarySingleFactorEquiv_matrix (g : G) :
    ((unitarySingleFactorEquiv p g).val : Matrix (Fin n) (Fin n) ℂ) =
      unitaryMatrices ι n p g default := rfl

/-- Transport the Lie orbital integral for a singleton product to the
matrix group of its factor, with the pushforward measure. -/
theorem unitaryLieTorusOrbitGroupIntegral_eq_singleFactor
    [MeasurableSpace (U default)] [BorelSpace (U default)]
    (μ : Measure G) (F : A → ℂ) (θ : TorusAngles ι n) :
    unitaryLieTorusOrbitGroupIntegral μ F θ =
      ∫ g : U default, F (fun _ => (g⁻¹).val.val *
        Matrix.diagonal (fun k => (θ (default, k) : ℂ) * Complex.I) * g.val.val)
        ∂(μ.map (unitarySingleFactorEquiv p)) := by
  let e := unitarySingleFactorEquiv (n := n) p
  rw [← show (e.toHomeomorph.toMeasurableEquiv : G → U default) = e from rfl, integral_map_equiv]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => congrArg F <| funext fun i => by
    rw [Subsingleton.elim i default]
    change (unitaryMatrices ι n p g⁻¹ default * torusAngleMap ι n θ default *
      unitaryMatrices ι n p g default) = ((e g)⁻¹).val.val * _ * (e g).val.val
    rw [← map_inv e g, torusAngleMap_apply]
    rfl

end Singleton

end

end Langlands.RealReductive
