import Langlands.Global.SimilitudeCofiniteResidueMass
import Langlands.Global.QuadraticResidueProduct
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

noncomputable section

open AlgebraicGeometry Filter Module NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionResidue Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme.HermitianMatrix Langlands.GroupScheme.SU3Root
open scoped NNReal NumberField TensorProduct Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "V" => Global.FinitePlace ℚ
local notation "O" v:max => adicCompletionIntegers ℚ v
local notation "k" v:max => IsLocalRing.ResidueField (O v)

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B)

local notation "E₀" => RationalCenter B
local notation "F₀" => AlgebraInvolution.rationalFixedCenter σ
local notation "Sv" v:max => O v ⊗[𝓞 ℚ] (𝓞 E₀)
local notation "hCoef" v:max => completedHermitianCoefficientEquiv_involutive σ v
local notation "c" v:max => RingModel.tensorInvolution (hCoef v) (CommAlgCat.of (O v) (k v))

/-- The quadratic residue sign for the centre over its fixed field. -/
def centerResidueSign (w : Global.FinitePlace σ.rationalFixedCenter) : ℝ :=
  quadraticResidueSign (𝓞 E₀ ⧸ w.asIdeal.map (algebraMap (𝓞 F₀) (𝓞 E₀)))

omit [FiniteDimensional ℚ B] in
@[simp] theorem abs_centerResidueSign (w : Global.FinitePlace σ.rationalFixedCenter) :
    |σ.centerResidueSign w| = 1 := abs_quadraticResidueSign _

/-- The product of residue volume factors above one rational place. -/
def kernelEulerVolume (n : ℕ) (v : V) : ℝ≥0 :=
  ∏ w : FinitePlacesAbove F₀ v,
    specialUnitaryEulerVolume n w.val.asIdeal.absNorm (σ.centerResidueSign w.val)

theorem hasProd_pos_kernelEulerVolume (n : ℕ) (U : Set V) :
    ∃ L : ℝ≥0, 0 < L ∧ HasProd (fun v : U => σ.kernelEulerVolume n v.val) L :=
  hasProd_pos_specialUnitaryEulerVolume_above U n σ.centerResidueSign
    (fun w => (σ.abs_centerResidueSign w).le)

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra

set_option maxHeartbeats 1000000 in
theorem eventually_normalizedResidueOrder_eq_kernelEulerVolume (hσ : σ.IsSecondKind)
    (Λ : Subring B) (n : ℕ) :
    ∀ᶠ v : V in cofinite, ∀ D : σ.CompletedHermitianOrderChart Λ v (n + 1),
      D.normalizedResidueOrder = σ.kernelEulerVolume (n + 1) v := by
  have : Algebra.IsQuadraticExtension F₀ E₀ := σ.isQuadraticExtension_rationalFixedCenter hσ
  let s := (RingOfIntegers.mapAlgEquiv (conjugation F₀ E₀)).toRingEquiv
  have hs : Function.Involutive s := fun x => RingOfIntegers.ext (conjugation_involutive F₀ E₀ x)
  have hF (x : 𝓞 F₀) : s (algebraMap (𝓞 F₀) (𝓞 E₀) x) = algebraMap (𝓞 F₀) (𝓞 E₀) x :=
    (RingOfIntegers.mapAlgEquiv (conjugation F₀ E₀)).commutes x
  filter_upwards [σ.eventually_completedHermitian_unit_difference hσ,
    eventually_ramificationIdx_eq_one ℚ F₀] with v hv hram
  intro D
  obtain ⟨τ, hτ⟩ := hv
  let e := completedTensorResidueEquiv v E₀
  have he (x : 𝓞 E₀) : (c v).bar (e (Ideal.Quotient.mk _ x)) = e (Ideal.Quotient.mk _ (s x)) := by
    simp only [e, completedTensorResidueEquiv_mk]
    change (completedHermitianCoefficientEquiv σ v ((1 : O v) ⊗ₜ[𝓞 ℚ] x)) ⊗ₜ[O v] (1 : k v) = _
    congr 1
    change (1 : O v) ⊗ₜ[𝓞 ℚ] _ = _
    congr 1
    exact RingOfIntegers.ext (Subtype.ext (σ.apply_center_eq_conjugation hσ x))
  have hu : IsUnit ((τ ⊗ₜ[O v] (1 : k v)) - (c v).bar (τ ⊗ₜ[O v] (1 : k v))) := by
    have hu := hτ.map (Algebra.TensorProduct.includeLeft (R := O v) (S := O v) (A := Sv v) (B := k v))
    rw [_root_.map_sub] at hu
    exact hu
  unfold CompletedHermitianOrderChart.normalizedResidueOrder
  rw [card_adicResidueField]
  convert normalizedFiniteGroupOrder_intermediateResidue s hs hF v
    (fun w => hram w.val w.property) e he hu D.residueForm using 1
  · congr 3
    exact Subsingleton.elim _ _
  unfold kernelEulerVolume
  congr 2

end Langlands.Shimura.AlgebraInvolution
