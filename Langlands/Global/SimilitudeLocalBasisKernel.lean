import Langlands.Global.SimilitudeLocalSpecialUnitaryTraceHaar
import Langlands.Global.RationalGramProductFormula

noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Module NumberField Set TopologicalSpace Topology
open Langlands.Algebra Langlands.Global
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped TensorProduct Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [FiniteDimensional ℚ B] [IsSimpleRing B]
  (σ : AlgebraInvolution ℚ B) (v : Global.FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v
local notation "A" => K ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology K A
private local instance : Algebra ℚ K := inferInstance
private local instance : Algebra K A := inferInstance
private local instance : NontriviallyNormedField K := completionNormedField v
private local instance : NormedRing A := leftRegularNormedRing (finBasis K A)
private local instance : NormedAlgebra K A := leftRegularNormedAlgebra (finBasis K A)
private local instance : IsUltrametricDist A := leftRegularNormedRing_ultrametric (finBasis K A)
private local instance : LocallyCompactSpace K :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance : ProperSpace K :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K

attribute [local instance 2000] LieRing.ofAssociativeRing

private abbrev localInvolution : AlgebraInvolution K A := σ.baseChange K

local notation "τ" => localInvolution σ v
local notation "L" => AlgebraInvolution.similitudeLieAlgebra τ
local notation "G" => AlgebraInvolution.similitudes τ
local notation "S" => σ.rationalSpecialUnitaryLie
local notation "P" => Submodule.baseChange K S

private local instance : ProperSpace P := FiniteDimensional.proper K P
private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

variable {T : Type*} [Group T] (f : (localInvolution σ v).similitudes →* T)
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "D" => closedBall (0 : L) r
local notation "C" => normSimilitudeCongruence τ hr.le hr₁
local notation "μ" => localSubspaceTraceHaar v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate

private local instance : MeasurableSpace f.ker := borel f.ker
private local instance : BorelSpace f.ker := ⟨rfl⟩
open Langlands.Global.RationalLattice
open scoped NNReal ENNReal

/-- Basis normalization of a local kernel Haar measure. Its small congruence
volumes agree with the Lie ball volumes for additive Haar giving the integral
coordinate lattice of the chosen rational basis volume one. -/
def IsLocalSpecialUnitaryBasisHaar {n : ℕ} (β : Basis (Fin n) ℚ S) (ν : Measure f.ker) : Prop :=
  let bK := (β.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K S)
  ν.IsHaarMeasure ∧ ∃ η : Measure P, η.IsAddHaarMeasure ∧ η (localCoordinateLattice v bK) = 1 ∧
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, ∀ (hs : 0 < s) (hs₁ : s < 1), s ≤ t →
      ν ((τ).normSimilitudeKernelCongruence f hs hs₁) =
        η (Subtype.val ⁻¹' closedBall (0 : A) s)

/-- Dividing the local trace measure by the local Gram factor gives the
normalization determined by a rational Lie basis at every finite place. -/
theorem isLocalSpecialUnitaryBasisHaar_smul {n : ℕ} (β : Basis (Fin n) ℚ S)
    (e : D ≃ₜ C) (h : σ.IsIsometricLocalNormMultiplierTraceBox v hr hr₁ e f) :
    σ.IsLocalSpecialUnitaryBasisHaar v f β
      ((finiteRationalGramFactor v (σ.rationalSpecialUnitaryLieTraceForm.toMatrix β).det)⁻¹ •
        σ.localSpecialUnitaryTraceHaar v f hr hr₁ e h.kernel_iff) := by
  let d := (σ.rationalSpecialUnitaryLieTraceForm.toMatrix β).det
  let c := finiteRationalGramFactor v d
  let bK := (β.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K S)
  let ν := σ.localSpecialUnitaryTraceHaar v f hr hr₁ e h.kernel_iff
  let : ν.IsHaarMeasure := σ.isHaarMeasure_localSpecialUnitaryTraceHaar v f hr hr₁ e h.kernel_iff
  let : (μ).IsAddHaarMeasure := (localSubspaceTraceHaar_spec v S _).1
  have hd : d ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero β).mp
    σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  have hc : c ≠ 0 := by
    simpa [c, finiteRationalGramFactor] using (map_ne_zero (algebraMap ℚ K)).mpr hd
  refine ⟨Measure.IsHaarMeasure.nnreal_smul ν (inv_ne_zero hc), c⁻¹ • μ,
    Measure.IsAddHaarMeasure.nnreal_smul μ (inv_ne_zero hc), ?_, r, hr, ?_⟩
  · have hdet : ((localSubspaceTraceForm v S).toMatrix bK).det = algebraMap ℚ K d :=
      det_regularTraceForm_restrict_baseChange S β
    have hcoe : (c : ℝ) = Real.sqrt ‖algebraMap ℚ K d‖ := Real.coe_sqrt
    change (c⁻¹ • μ) (localCoordinateLattice v bK) = 1
    erw [Measure.coe_nnreal_smul_apply, (localSubspaceTraceHaar_spec v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate).2 n bK, hdet,
      ← hcoe, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, inv_mul_cancel₀ hc, ENNReal.coe_one]
  · intro s hs hs₁ hsr
    rw [Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      σ.measure_localSpecialUnitaryTraceHaar_le v f hr hr₁ e h.kernel_iff h.haar.1 h.dist_eq hs hsr]
    rfl

/-- In the presence of a kernel chart the small-ball condition fixes Haar
measure uniquely. -/
theorem IsLocalSpecialUnitaryBasisHaar.unique {n : ℕ} (β : Basis (Fin n) ℚ S)
    (e : D ≃ₜ C) (h : σ.IsIsometricLocalNormMultiplierTraceBox v hr hr₁ e f)
    {ν ν' : Measure f.ker} (hν : σ.IsLocalSpecialUnitaryBasisHaar v f β ν)
    (hν' : σ.IsLocalSpecialUnitaryBasisHaar v f β ν') : ν = ν' := by
  obtain ⟨hν, η, hη, hm, t, ht, hball⟩ := hν
  obtain ⟨hν', η', hη', hm', t', ht', hball'⟩ := hν'
  let bK := (β.baseChange K).map (Submodule.toBaseChange.toLinearEquiv K S)
  let : IsModuleTopology K P := isModuleTopologyOfFiniteDimensional
  obtain ⟨hc, ho⟩ := isCompact_isOpen_localCoordinateLattice v bK
  let Q : PositiveCompacts P := ⟨⟨localCoordinateLattice v bK, hc⟩,
    ho.interior_eq.symm ▸ ⟨0, by simp [localCoordinateLattice]⟩⟩
  have heq : η = η' := (addHaarMeasure_unique η Q).trans
    ((congrArg (· • addHaarMeasure Q) (hm.trans hm'.symm)).trans (addHaarMeasure_unique η' Q).symm)
  let s := min r (min t t')
  have hs : 0 < s := lt_min hr (lt_min ht ht')
  have hsr : s ≤ r := min_le_left _ _
  have hst : s ≤ min t t' := min_le_right _ _
  let J₀ := normSimilitudeKernelCongruence τ f hs (hsr.trans_lt hr₁)
  have hJ := σ.isCompact_normSimilitudeKernelCongruence v f hr hr₁ e h.kernel_iff
  have hsub : (J₀ : Set f.ker) ⊆ normSimilitudeKernelCongruence τ f hr hr₁ := fun g hg =>
    (show ‖((τ).underlyingUnit g.val : A) - 1‖ ≤ s from hg).trans hsr
  let K₀ : PositiveCompacts f.ker :=
    ⟨⟨J₀, hJ.of_isClosed_subset J₀.isClosed hsub⟩,
      J₀.isOpen.interior_eq.symm ▸ ⟨1, J₀.one_mem⟩⟩
  let : LocallyCompactSpace f.ker := K₀.locallyCompactSpace_of_group
  let : SecondCountableTopology K := finiteCompletion_secondCountableTopology ℚ v
  let : SecondCountableTopology G := Shimura.KottwitzLocal.points_secondCountableTopology σ K
  let : SecondCountableTopology f.ker := IsEmbedding.subtypeVal.secondCountableTopology
  have hmass : ν K₀ = ν' K₀ := by
    subst η'
    exact (hball s hs (hsr.trans_lt hr₁) (le_min_iff.mp hst).1).trans
      (hball' s hs (hsr.trans_lt hr₁) (le_min_iff.mp hst).2).symm
  exact (haarMeasure_unique ν K₀).trans
    ((congrArg (· • haarMeasure K₀) hmass).trans (haarMeasure_unique ν' K₀).symm)

end Langlands.Shimura.AlgebraInvolution
