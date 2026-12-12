import Langlands.Global.LocalOrderSubspaceTrace
import Langlands.Global.SimilitudeLocalKernelOrderVolume
import Langlands.Global.SimilitudeCofiniteKernelTraceHaar

/-! # Deep kernel level masses at places of unit trace-lattice mass -/

noncomputable section

open MeasureTheory Metric Module NumberField Set
open Langlands.Algebra Langlands.Global Langlands.Global.RationalLattice
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal Pointwise TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Langlands.Global.RationalLattice

open Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v
private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
private local instance (v : V) : NontriviallyNormedField (K v) :=
  Langlands.Shimura.completionNormedField v
private local instance (v : V) (Q : Submodule (K v) (A v)) : MeasurableSpace Q := borel Q

/-- At almost all finite places, dilating a completed order by a nonzero scalar
multiplies the unit trace volume in a rational subspace by the determinant norm
of the dilation. -/
theorem eventually_localSubspaceTraceVolume_smul_order (Λ : Subring B)
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (P : Submodule ℚ B) (hP : ((regularTraceForm ℚ B).restrict P).Nondegenerate) :
    ∀ᶠ v : V in Filter.cofinite, ∀ (a : K v), a ≠ 0 →
      localSubspaceTraceVolume v P hP (a • (localCompletedOrder Λ v : Set (A v))) =
        (‖a‖₊ : ℝ≥0∞) ^ finrank ℚ P := by
  let n := finrank ℚ P
  let b := finBasis ℚ P
  filter_upwards [eventually_localOrderSubspaceLattice_eq Λ hfg hspan P b,
    eventually_measure_localOrderSubspaceLattice_eq_one Λ hfg hspan P hP] with v hlat hunit a ha
  let Q := P.baseChange (K v)
  let c : Basis (Fin n) (K v) Q :=
    (b.baseChange (K v)).map (Submodule.toBaseChange.toLinearEquiv (K v) P)
  let e : Q ≃ₗ[K v] Q := LinearEquiv.smulOfUnit (Units.mk0 a ha)
  let O := localCompletedOrder Λ v
  have he (x : Q) : e x = a • x := rfl
  have hscaled : (Subtype.val : Q → A v) ⁻¹' (a • (O : Set (A v))) =
      e '' localOrderSubspaceLattice v Λ P := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have hx := congrArg Subtype.val (e.apply_symm_apply x)
      change a • ((e.symm x : Q) : A v) = (x : A v) at hx
      have hyx := smul_right_injective (M := A v) ha (hxy.trans hx.symm)
      change ((e.symm x : Q) : A v) ∈ O
      exact hyx ▸ hy
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, (congrArg Subtype.val (he y)).symm⟩
  have hcoordinates : e '' localCoordinateLattice v c = localCoordinateLattice v (c.map e) := by
    change e.toEquiv '' localCoordinateLattice v c = _
    rw [e.toEquiv.image_eq_preimage_symm]
    rfl
  let D := localSubspaceTraceForm v P
  have hgram : D.toMatrix (c.map e) = (a ^ 2) • D.toMatrix c := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Basis.map_apply, he, map_smul,
      LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, pow_two, mul_assoc]
  have hmass : ENNReal.ofReal (Real.sqrt ‖(D.toMatrix c).det‖) = 1 := by
    rw [hlat, (localSubspaceTraceHaar_spec v P hP).2] at hunit
    exact hunit
  rw [localSubspaceTraceVolume, hscaled, hlat, hcoordinates, (localSubspaceTraceHaar_spec v P hP).2]
  change ENNReal.ofReal (Real.sqrt ‖(D.toMatrix (c.map e)).det‖) = _
  rw [hgram, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, norm_pow, ← pow_mul,
    Nat.mul_comm 2, pow_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) _), ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _),
    hmass, mul_one, ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

end Langlands.Global.RationalLattice

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)
local notation "G" σ:max v:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ (K v))

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v
private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
private local instance (v : V) : NontriviallyNormedField (K v) := completionNormedField v

/-- The order subgroup of natural-number level `N` in the local norm-multiplier kernel. -/
def localKernelOrderLevel (σ : AlgebraInvolution ℚ B) (v : V)
    {T : Type*} [Group T] (f : G σ v →* T) (Λ : Subring B) (N : ℕ) : Subgroup f.ker :=
  ((σ.baseChange (K v)).orderCongruenceSubgroup (localCompletedOrder Λ v) N).subgroupOf f.ker

variable [Nontrivial B] [IsSimpleRing B]

private local instance (v : V) : NormedRing (A v) := leftRegularNormedRing (finBasis (K v) (A v))
private local instance (v : V) : NormedAlgebra (K v) (A v) :=
  leftRegularNormedAlgebra (finBasis (K v) (A v))
private local instance (v : V) : IsUltrametricDist (A v) :=
  leftRegularNormedRing_ultrametric (finBasis (K v) (A v))
private local instance (v : V) : LocallyCompactSpace (K v) :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance (v : V) : ProperSpace (K v) :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (K v)
private local instance {H T : Type*} [Group H] [Group T] [TopologicalSpace H] (f : H →* T) :
    MeasurableSpace f.ker := borel _

attribute [local instance 2000] LieRing.ofAssociativeRing

/-- The trace Haar mass of a sufficiently deep principal congruence level at
almost every finite place is the norm of the level to the Lie dimension. -/
theorem eventually_exists_measure_localKernelOrderLevel
    {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∀ᶠ v : V in Filter.cofinite, ∀ P : σ.LocalTwistTraceBoxPair hσ a ha v,
      ∃ δ > (0 : ℝ), ∀ (N : ℕ), N ≠ 0 → ‖(N : K v)‖ < δ →
        P.kernelHaar (σ.localKernelOrderLevel v (σ.rationalNormMultiplierMap hσ (K v)) Λ N) =
          (‖(N : K v)‖₊ : ℝ≥0∞) ^ finrank ℚ σ.rationalSpecialUnitaryLie := by
  filter_upwards [eventually_localSubspaceTraceVolume_smul_order Λ hfg hspan
    σ.rationalSpecialUnitaryLie σ.rationalSpecialUnitaryLieTraceForm_nondegenerate] with v hv P
  obtain ⟨δ, hδ, hlevels⟩ := σ.exists_measure_localKernelOrderCongruencePoints v
    (σ.rationalNormMultiplierMap hσ (K v)) P.pos P.lt_one P.chart P.box.kernel_iff
    P.box.haar.1 P.box.dist_eq Λ hfg hspan
  refine ⟨δ, hδ, fun N hN hsmall => ?_⟩
  let : CharZero (K v) := Algebra.charZero_of_charZero ℚ (K v)
  have hN' : (N : K v) ≠ 0 := Nat.cast_ne_zero.mpr hN
  exact (hlevels (N : K v) hN' hsmall).trans (hv (N : K v) hN')

end Langlands.Shimura.AlgebraInvolution
