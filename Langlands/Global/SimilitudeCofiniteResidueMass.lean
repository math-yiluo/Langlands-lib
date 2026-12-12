import Langlands.Global.SimilitudeCofiniteHermitianChart
import Langlands.Global.SimilitudeCompletedHermitianMass
import Langlands.Global.SpecialUnitaryLieDimension

noncomputable section

open AlgebraicGeometry Filter MeasureTheory Module NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Algebra Langlands.Global Langlands.Global.CompletionResidue Langlands.GroupScheme
open Langlands.GroupScheme.HermitianMatrix Langlands.HarmonicAnalysis.UnitConjugation
open scoped NNReal ENNReal TensorProduct Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

local notation "V" => Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "O" v:max => adicCompletionIntegers ℚ v
local notation "k" v:max => IsLocalRing.ResidueField (O v)

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

private theorem eventually_isUnit_two : ∀ᶠ v : V in cofinite, IsUnit (2 : O v) := by
  filter_upwards [KottwitzUnramified.eventually_integralCoefficients (2 : ℚ)⁻¹] with v hv
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hv⟩, Subtype.ext ?_⟩
  change ((2 : O v) : K v) * algebraMap ℚ (K v) (2 : ℚ)⁻¹ = 1
  have h : ((2 : O v) : K v) = algebraMap ℚ (K v) 2 := by
    rw [← one_add_one_eq_two, ← one_add_one_eq_two, _root_.map_add, _root_.map_one]
    rfl
  rw [h, ← _root_.map_mul, mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), _root_.map_one]

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B] [Nontrivial B] [IsSimpleRing B]
local notation "A" v:max => (K v ⊗[ℚ] B)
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

variable {Λ : Subring B} {v : V} {n : ℕ}

/-- The order of the residue special unitary group divided by the residue size
raised to the rational dimension of the special unitary group. -/
def CompletedHermitianOrderChart.normalizedResidueOrder
    (D : σ.CompletedHermitianOrderChart Λ v n) : ℝ≥0 :=
  normalizedFiniteGroupOrder (specialUnitarySubgroup D.residueForm) (Nat.card (k v))
    (finrank ℚ σ.rationalFixedCenter * (n ^ 2 - 1))

local notation "f₀" v:max => σ.rationalNormMultiplierMap hσ (K v)

set_option maxHeartbeats 1000000 in
/-- At almost all rational finite places, every local trace box gives the
normalized residue count for the mass of the full order intersection. -/
theorem eventually_measure_localKernelOrderLevel_one
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (hn : finrank (RationalCenter B) B = n * n) :
    ∀ᶠ v : V in cofinite, ∃ D : σ.CompletedHermitianOrderChart Λ v n,
      ∀ P : σ.LocalTwistTraceBoxPair hσ a ha v,
        P.kernelHaar (σ.localKernelOrderLevel v (f₀ v) Λ 1) = D.normalizedResidueOrder := by
  have : Nonempty (Fin n) := by
    have hpos := Module.finrank_pos (R := RationalCenter B) (M := B)
    rw [hn] at hpos
    exact Fin.pos_iff_nonempty.mp (Nat.pos_of_mul_pos_right hpos)
  filter_upwards [eventually_isUnit_two,
    eventually_completedHermitianOrderChart σ hσ Λ hfg hspan hn,
    eventually_measure_localKernelOrderLevel_primePower
      (σ := σ) (hσ := hσ) (a := a) (ha := ha) Λ hfg hspan] with v h₂ hchart hm
  obtain ⟨D⟩ := hchart
  refine ⟨D, fun P => ?_⟩
  let : P.kernelHaar.IsHaarMeasure := P.isHaarMeasure_kernelHaar
  unfold CompletedHermitianOrderChart.normalizedResidueOrder
  rw [pow_two, ← hn, ← finrank_rationalSpecialUnitaryLie σ hσ]
  exact measure_completedHermitianOrderLevel_one σ D.charts
    (completedHermitianCoefficientEquiv_involutive σ v) D.form h₂ D.adjoint_eq
    (mem_rationalNormMultiplierMap_ker_iff_completedHermitianMatrixChart D.charts σ hσ)
    Λ hfg hspan D.order_eq _ P.kernelHaar (hm P)

end Langlands.Shimura.AlgebraInvolution
