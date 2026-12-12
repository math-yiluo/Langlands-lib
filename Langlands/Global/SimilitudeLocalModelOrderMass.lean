import Langlands.Global.CompletionIntegersSmoothPointLifting
import Langlands.Global.RationalCompletionPrime
import Langlands.Global.SimilitudeLocalKernelLevelMass
import Langlands.Global.SimilitudeModelResidueMass

/-! # Kernel order masses from smooth integral models -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Module NumberField
open Langlands.Algebra Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis.UnitConjugation
open scoped CategoryTheory.MonObj ENNReal NNReal TensorProduct Topology

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Global.CompletionResidue

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "O" v:max => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "p" v:max => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)

/-- The natural-number level corresponding to the `(n + 1)`-st power of the
maximal ideal in the completed integers at a rational place. -/
def rationalPrimePowerLevel (v : V) (n : ℕ) : ℕ := (p v) ^ (n + 1)

theorem rationalPrimePowerLevel_ne_zero (v : V) (n : ℕ) : rationalPrimePowerLevel v n ≠ 0 :=
  pow_ne_zero _ (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero

theorem span_rationalPrimePowerLevel (v : V) (n : ℕ) :
    Ideal.span {(rationalPrimePowerLevel v n : O v)} =
      IsLocalRing.maximalIdeal (O v) ^ (n + 1) := by
  rw [maximalIdeal_adicCompletionIntegers_rat, Ideal.span_singleton_pow,
    rationalPrimePowerLevel, Nat.cast_pow]

end Langlands.Global.CompletionResidue

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global.CompletionResidue

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [Nontrivial B] [IsSimpleRing B]

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "O" v:max => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "k" v:max => IsLocalRing.ResidueField (O v)
local notation "A" v:max => (K v ⊗[ℚ] B)

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v
private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
private local instance (v : V) : NontriviallyNormedField (K v) := completionNormedField v
private local instance (v : V) : NormedRing (A v) := leftRegularNormedRing (finBasis (K v) (A v))
private local instance (v : V) : NormedAlgebra (K v) (A v) :=
  leftRegularNormedAlgebra (finBasis (K v) (A v))
private local instance (v : V) : IsUltrametricDist (A v) :=
  leftRegularNormedRing_ultrametric (finBasis (K v) (A v))
private local instance (v : V) : LocallyCompactSpace (K v) :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance (v : V) : ProperSpace (K v) :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (K v)
private local instance (v : V) : HenselianLocalRing (O v) :=
  adicCompletionIntegers_henselian (RingOfIntegers ℚ) ℚ v
private local instance {H T : Type*} [Group H] [Group T] [TopologicalSpace H] (f : H →* T) :
    MeasurableSpace f.ker := borel _
private local instance {H T : Type*} [Group H] [Group T] [TopologicalSpace H] (f : H →* T) :
    BorelSpace f.ker := ⟨rfl⟩

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}

local notation "f₀" v:max => σ.rationalNormMultiplierMap hσ (K v)
local notation "d₀" => finrank ℚ σ.rationalSpecialUnitaryLie
local notation "D" v:max Λ:max N:max => σ.localKernelOrderLevel v (f₀ v) Λ N

/-- At almost every place the deep prime-power levels have masses given by
inverse powers of the residue-field cardinality. -/
theorem eventually_measure_localKernelOrderLevel_primePower
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ v : V in cofinite, ∀ P : σ.LocalTwistTraceBoxPair hσ a ha v, ∀ᶠ n : ℕ in atTop,
      P.kernelHaar (D v Λ (rationalPrimePowerLevel v n)) =
        (((Nat.card (k v) : ℝ≥0∞) ^ d₀)⁻¹) ^ (n + 1) := by
  filter_upwards [eventually_exists_measure_localKernelOrderLevel
    (σ := σ) (hσ := hσ) (a := a) (ha := ha) Λ hfg hspan] with v hv P
  obtain ⟨δ, hδ, hlevel⟩ := hv P
  let p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hp : Nat.Prime p := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq : (1 : ℝ) < Nat.card (k v) := by
    rw [card_adicResidueField_rat]
    exact_mod_cast hp.one_lt
  have hnorm : ‖(p : K v)‖ < 1 := by
    rw [norm_residuePrime_rat]
    exact inv_lt_one_of_one_lt₀ hq
  have hpow : Tendsto (fun n : ℕ => ‖(p : K v)‖ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm)
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖(p : K v)‖ ^ (n + 1) < δ :=
    hpow.eventually (gt_mem_nhds hδ)
  have henorm : (‖(p : K v)‖₊ : ℝ≥0∞) = (Nat.card (k v) : ℝ≥0∞)⁻¹ := by
    change ‖(p : K v)‖ₑ = (Nat.card (k v) : ℝ≥0∞)⁻¹
    rw [← ofReal_norm, norm_residuePrime_rat,
      ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hq), ENNReal.ofReal_natCast]
  filter_upwards [hsmall] with n hn
  have hn' : ‖(rationalPrimePowerLevel v n : K v)‖ < δ := by
    simpa only [rationalPrimePowerLevel, Nat.cast_pow, norm_pow] using hn
  rw [hlevel _ (rationalPrimePowerLevel_ne_zero v n) hn',
    rationalPrimePowerLevel, Nat.cast_pow, nnnorm_pow, ENNReal.coe_pow, henorm,
    ← pow_mul, Nat.mul_comm, pow_mul, ENNReal.inv_pow]

/-- An integral model that realizes the order and its prime-power levels
computes the order mass through its special fibre. -/
theorem LocalTwistTraceBoxPair.measure_localKernelOrderLevel_one_of_integralModel
    {v : V} (P : σ.LocalTwistTraceBoxPair hσ a ha v)
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    {G : GroupScheme (Spec (CommRingCat.of (K v)))} [IsAffineHom G.X.hom]
    (M : IntegralModel (O v) (K v) G) (hM : M.IsSmooth)
    (b : Basis (Fin d₀) (O v) M.LieModule) [Finite (rationalPoints M.specialFibre)]
    (f : rationalPoints G →* (f₀ v).ker) (hf : Function.Injective f)
    (hU : M.integralPoints.map f = D v Λ 1)
    (hJ : ∀ n : ℕ, (M.congruenceSubgroupAt n.succPNat).map f =
      D v Λ (rationalPrimePowerLevel v n))
    (hm : ∀ᶠ n : ℕ in atTop, P.kernelHaar (D v Λ (rationalPrimePowerLevel v n)) =
      (((Nat.card (k v) : ℝ≥0∞) ^ d₀)⁻¹) ^ (n + 1)) :
    P.kernelHaar (D v Λ 1) = M.normalizedResiduePointCount d₀ := by
  obtain ⟨n, hn⟩ := hm.exists
  have hmeas (N : ℕ) (hN : N ≠ 0) : MeasurableSet (D v Λ N : Set (f₀ v).ker) := by
    exact ((σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan hN v).2.preimage
      continuous_subtype_val).measurableSet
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
  let : P.kernelHaar.IsHaarMeasure := P.isHaarMeasure_kernelHaar
  exact M.measure_integralPoints_of_measure_congruenceSubgroupAt hM hprincipal hne b n f hf
    (hJ n) hU (hmeas _ (rationalPrimePowerLevel_ne_zero v n)) (hmeas _ one_ne_zero) P.kernelHaar hn

end Langlands.Shimura.AlgebraInvolution
