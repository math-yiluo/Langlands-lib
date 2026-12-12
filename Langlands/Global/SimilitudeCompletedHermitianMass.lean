import Langlands.Global.SimilitudeCompletedHermitianLevels
import Langlands.Global.SimilitudeLocalModelOrderMass
import Langlands.Global.SimilitudeModelCongruenceRank

/-! # Residue counts and completed Hermitian order masses -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionResidue Langlands.GroupScheme
open Langlands.GroupScheme.HermitianMatrix Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj ENNReal TensorProduct

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "V" => Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "O" v:max => adicCompletionIntegers ℚ v
local notation "k" v:max => IsLocalRing.ResidueField (O v)
local notation "S" v:max E:max => O v ⊗[𝓞 ℚ] 𝓞 E
local notation "L" v:max E:max => (S v E) ⊗[O v] K v

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v
private local instance (v : V) : HenselianLocalRing (O v) :=
  adicCompletionIntegers_henselian (RingOfIntegers ℚ) ℚ v
private local instance (v : V) : SecondCountableTopology (K v) :=
  finiteCompletion_secondCountableTopology ℚ v

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {v : V} {n : ℕ}

private local instance (priority := high) : Algebra ℚ (RationalCenter B) :=
  DivisionRing.toRatAlgebra
private local instance (v : V) : TopologicalSpace (K v ⊗[ℚ] B) := moduleTopology (K v) _
private local instance (v : V) : IsTopologicalRing (K v ⊗[ℚ] B) :=
  IsModuleTopology.isTopologicalRing (K v) _

local notation "E₀" => RationalCenter B

variable (σ : AlgebraInvolution ℚ B) (φ : PlaceCharts (RationalCenter B) B v n)
  {c : (O v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B)) ≃ₐ[O v] (O v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B))}
  (hc : Function.Involutive c) (H : Form (RingModel.coefficientInvolution hc) (Fin n))
  {U : Subgroup (σ.baseChange (K v)).similitudes}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "C" => completedHermitianMatrixChart φ
local notation "τ" => σ.baseChange (K v)
local notation "Hₖ" => RingModel.tensorForm hc H (CommAlgCat.of (O v) (K v))
local notation "Hᵣ" => RingModel.tensorForm hc H (CommAlgCat.of (O v) (k v))
set_option quotPrecheck false in
local notation "J" Λ:max N:max =>
  ((τ).orderCongruenceSubgroup (localCompletedOrder Λ v) N).subgroupOf U

variable [Module.Finite (O v) (O v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B))]
  [Module.Projective (O v) (O v ⊗[𝓞 ℚ] 𝓞 (RationalCenter B))] [Nonempty (Fin n)]

/-- The special-fibre points of the completed Hermitian model are the
determinant-one isometries of its residue form. -/
def completedHermitianResidueEquiv (h₂ : IsUnit (2 : O v)) :
    rationalPoints (RingModel.integralModel hc H (K v) h₂).specialFibre ≃*
      specialUnitarySubgroup (Hᵣ) :=
  RingModel.baseChangeMatrixEquiv hc H (k v)

set_option maxHeartbeats 1000000 in
/-- In a completed Hermitian order chart, the deep prime-power masses
determine the level-one mass by the residue determinant-one isometry count. -/
theorem measure_completedHermitianOrderLevel_one
    (h₂ : IsUnit (2 : O v))
    (hchart : ∀ x : K v ⊗[ℚ] B, C (τ x) =
      ((Hₖ).gram.inv : Matrix (Fin n) (Fin n) (L v E₀)) *
        HermitianMatrix.adjoint (RingModel.tensorInvolution hc (CommAlgCat.of (O v) (K v)))
          (C x) * (Hₖ).gram.val)
    (hU : ∀ g : (τ).similitudes, g ∈ U ↔
      (τ).multiplier g = 1 ∧ (C ((τ).underlyingUnit g : K v ⊗[ℚ] B)).det = 1)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (horder : (integralMatrices (RationalCenter B) v n).comap
      (rationalCenterChartEquiv φ).toRingHom = localCompletedOrder Λ v)
    (d : ℕ) (mass : Measure U) [mass.IsMulLeftInvariant]
    (hm : ∀ᶠ i : ℕ in atTop, mass (J Λ (rationalPrimePowerLevel v i)) =
      (((Nat.card (k v) : ℝ≥0∞) ^ d)⁻¹) ^ (i + 1)) :
    mass (J Λ 1) = normalizedFiniteGroupOrder (specialUnitarySubgroup (Hᵣ)) (Nat.card (k v)) d := by
  let model := RingModel.integralModel hc H (K v) h₂
  obtain ⟨e, he, heLevel⟩ :=
    exists_equiv_completedHermitianOrderLevels φ hc H h₂ hchart hU Λ horder
  let eResidue := completedHermitianResidueEquiv hc H h₂
  have : Finite (k v ⊗[O v] (S v E₀)) := Module.finite_of_finite (k v)
  have : Finite ((S v E₀) ⊗[O v] k v) :=
    Finite.of_injective _ (Algebra.TensorProduct.comm (O v) (S v E₀) (k v)).injective
  have : Finite (rationalPoints model.specialFibre) :=
    Finite.of_injective (fun x => (eResidue x).1.val)
      (Units.val_injective.comp (Subtype.val_injective.comp eResidue.injective))
  have hprincipal : (IsLocalRing.maximalIdeal (O v)).IsPrincipal := by
    rw [maximalIdeal_adicCompletionIntegers_rat]
    infer_instance
  have hne : IsLocalRing.maximalIdeal (O v) ≠ ⊥ := by
    rw [maximalIdeal_adicCompletionIntegers_rat, ne_eq, Ideal.span_singleton_eq_bot]
    let : CharZero (K v) := Algebra.charZero_of_charZero ℚ (K v)
    intro hz
    have hcast : ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : K v) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg (O v).subtype hz
    exact (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero (Nat.cast_eq_zero.mp hcast)
  have hmeas (N : ℕ) (hN : N ≠ 0) : MeasurableSet (J Λ N : Set U) :=
    ((σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan hN v).2.preimage
      continuous_subtype_val).measurableSet
  have hintegral : model.integralPoints.map e.toMonoidHom = J Λ 1 := he
  have hlevel (i : ℕ) : (model.congruenceSubgroupAt i.succPNat).map e.toMonoidHom =
      J Λ (rationalPrimePowerLevel v i) :=
    heLevel _ _ (by simpa only [Nat.succPNat_coe] using (span_rationalPrimePowerLevel v i).symm)
  have : IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap (O v) (K v))).obj
      (RingModel.groupScheme hc H)).X.hom := by
    have : IsAffineHom model.group.X.hom := model.affine
    change IsAffineHom (Limits.pullback.snd model.group.X.hom _)
    infer_instance
  calc
    mass (J Λ 1) = mass (model.integralPoints.map e.toMonoidHom : Set U) := by
      rw [hintegral]
    _ = model.normalizedResiduePointCount d :=
      model.measure_integralPoints_of_eventually_measure_congruenceSubgroupAt
        (RingModel.integralModel_isSmooth hc H (K v) h₂) hprincipal hne d e.toMonoidHom
        e.injective mass (by simpa only [hintegral] using hmeas 1 one_ne_zero)
        (fun i => by simpa only [hlevel] using hmeas _ (rationalPrimePowerLevel_ne_zero v i))
        (by simpa only [hlevel] using hm)
    _ = _ := by
      unfold IntegralModel.normalizedResiduePointCount normalizedFiniteGroupOrder
      rw [Nat.card_congr eResidue.toEquiv]

end Langlands.Shimura.AlgebraInvolution
