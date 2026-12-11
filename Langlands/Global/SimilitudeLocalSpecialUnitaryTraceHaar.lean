import Langlands.Global.SimilitudeLocalKernelNormalization
import Langlands.Global.SimilitudeLocalTwistTraceBoxes

/-! # Finite-place trace Haar on the special unitary kernel -/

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
local notation "J" => normSimilitudeKernelCongruence τ f hr hr₁
local notation "μ" => localSubspaceTraceHaar v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate

private local instance : MeasurableSpace f.ker := borel f.ker
private local instance : BorelSpace f.ker := ⟨rfl⟩

omit [Nontrivial B] in
private theorem baseChange_rationalSpecialUnitaryLie_le :
    P ≤ (L).toSubmodule := by
  intro x hx
  change x ∈ L
  have h := (σ.similitudeLieSumEquiv K (0, ⟨x, hx⟩)).property
  simpa only [SetLike.mem_coe, coe_similitudeLieSumEquiv, Submodule.coe_zero, zero_add] using h

/-- The kernel congruence subgroup is compact in the special unitary chart. -/
theorem isCompact_normSimilitudeKernelCongruence (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) :
    IsCompact (J : Set f.ker) := by
  let eK := normSimilitudeKernelChart (F := K) («A» := A) τ f hr hr₁
    (σ.baseChange_rationalSpecialUnitaryLie_le v) e hker
  let : CompactSpace (closedBall (0 : P) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace J := eK.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- Haar on a local norm-multiplier kernel with trace normalization on the
special unitary Lie space. -/
def localSpecialUnitaryTraceHaar (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) : Measure f.ker := by
  let eK : closedBall (0 : P) r ≃ₜ J :=
    normSimilitudeKernelChart (F := K) («A» := A) τ f hr hr₁
      (σ.baseChange_rationalSpecialUnitaryLie_le v) e hker
  exact normSimilitudeKernelHaar (F := K) («A» := A) τ f hr hr₁ eK μ

theorem isHaarMeasure_localSpecialUnitaryTraceHaar (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) :
    (σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker).IsHaarMeasure := by
  let : (μ).IsAddHaarMeasure := (localSubspaceTraceHaar_spec v S _).1
  exact (τ).isHaarMeasure_normSimilitudeKernelHaar f hr hr₁ _ μ

theorem measure_localSpecialUnitaryTraceHaar (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) :
    σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker J =
      localSubspaceTraceVolume v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
        (closedBall (0 : A) r) :=
  (τ).normSimilitudeKernelHaar_apply f hr hr₁ _ μ

omit [IsSimpleRing B] in
/-- The kernel chart subgroup is the inverse image of the special unitary
exponential box under the inclusion of the kernel. -/
theorem preimage_localSpecialUnitaryTraceChartImage (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P) :
    (Subtype.val : f.ker → G) ⁻¹'
      σ.localSpecialUnitaryTraceChartImage v hr hr₁ e = (J : Set f.ker) := by
  ext g
  change g.val ∈ σ.localSpecialUnitaryTraceChartImage v hr hr₁ e ↔ g ∈ (J : Set f.ker)
  constructor
  · rintro ⟨u, _, hu⟩
    change ‖(AlgebraInvolution.underlyingUnit τ g.val : A) - 1‖ ≤ r
    rw [← hu]
    exact u.property
  · intro hg
    let u : C := ⟨g.val, hg⟩
    let x := e.symm u
    have hex : e x = u := e.apply_symm_apply u
    have hx : (x.val : A) ∈ P := (hker x).mp
      (by rw [hex]; exact MonoidHom.mem_ker.mp g.property)
    exact ⟨e x, ⟨x, ((τ).mem_similitudeLieSubmoduleBall hr).mpr ⟨hx, x.property⟩, rfl⟩,
      (congrArg Subtype.val hex)⟩

/-- The trace-normalized mass on every smaller norm congruence subgroup of
the norm-multiplier kernel is the additive trace volume of its Lie ball. -/
theorem measure_localSpecialUnitaryTraceHaar_le (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P)
    (he : ∀ x : D, ((e x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    (hDist : ∀ x y, dist ((e x).val.1.1 : A) ((e y).val.1.1 : A) = dist x y)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker
        ((τ).normSimilitudeKernelCongruence f hs (hsr.trans_lt hr₁)) =
      localSubspaceTraceVolume v S σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
        (closedBall (0 : A) s) := by
  let ν := σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  let : ν.IsHaarMeasure := σ.isHaarMeasure_localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  let : (μ).IsAddHaarMeasure := (localSubspaceTraceHaar_spec v S _).1
  have he0 : ((e ⟨0, mem_closedBall_self hr.le⟩).val.1.1 : A) = 1 :=
    (he _).trans (NormedSpace.exp_zero)
  exact (τ).measure_normSimilitudeKernelCongruence_le f hr hr₁
    (σ.baseChange_rationalSpecialUnitaryLie_le v) e hker hDist μ ν
    (σ.measure_localSpecialUnitaryTraceHaar v f hr hr₁ e hker) he0 hs hsr

/-- The trace normalization on the kernel is independent of the radius and
the isometric exponential chart. -/
theorem localSpecialUnitaryTraceHaar_eq (e : D ≃ₜ C)
    (hker : ∀ x : D, f (e x).val = 1 ↔ (x.val : A) ∈ P)
    (he : ∀ x : D, ((e x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    (hdist : ∀ x y, dist ((e x).val.1.1 : A) ((e y).val.1.1 : A) = dist x y)
    {r' : ℝ} (hr' : 0 < r') (hr₁' : r' < 1)
    (e' : closedBall (0 : L) r' ≃ₜ normSimilitudeCongruence τ hr'.le hr₁')
    (hker' : ∀ x : closedBall (0 : L) r', f (e' x).val = 1 ↔ (x.val : A) ∈ P)
    (he' : ∀ x : closedBall (0 : L) r', ((e' x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    (hdist' : ∀ x y, dist ((e' x).val.1.1 : A) ((e' y).val.1.1 : A) = dist x y) :
    σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker =
      σ.localSpecialUnitaryTraceHaar v f hr' hr₁' e' hker' := by
  let s := min r r'
  have hs : 0 < s := lt_min hr hr'
  have hsr : s ≤ r := min_le_left _ _
  have hsr' : s ≤ r' := min_le_right _ _
  let J₀ := normSimilitudeKernelCongruence τ f hs (hsr.trans_lt hr₁)
  have hJ := σ.isCompact_normSimilitudeKernelCongruence v f hr hr₁ e hker
  have hsub : (J₀ : Set f.ker) ⊆ J := fun g hg =>
    (show ‖((τ).underlyingUnit g.val : A) - 1‖ ≤ s from hg).trans hsr
  let K₀ : PositiveCompacts f.ker :=
    ⟨⟨J₀, hJ.of_isClosed_subset J₀.isClosed hsub⟩,
      J₀.isOpen.interior_eq.symm ▸ ⟨1, J₀.one_mem⟩⟩
  let : LocallyCompactSpace f.ker := K₀.locallyCompactSpace_of_group
  let : SecondCountableTopology K := finiteCompletion_secondCountableTopology ℚ v
  let : SecondCountableTopology G := Shimura.KottwitzLocal.points_secondCountableTopology σ K
  let : SecondCountableTopology f.ker := IsEmbedding.subtypeVal.secondCountableTopology
  let ν := σ.localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  let ν' := σ.localSpecialUnitaryTraceHaar v f hr' hr₁' e' hker'
  let : ν.IsHaarMeasure := σ.isHaarMeasure_localSpecialUnitaryTraceHaar v f hr hr₁ e hker
  let : ν'.IsHaarMeasure := σ.isHaarMeasure_localSpecialUnitaryTraceHaar v f hr' hr₁' e' hker'
  have hmass : ν K₀ = ν' K₀ :=
    (σ.measure_localSpecialUnitaryTraceHaar_le v f hr hr₁ e hker he hdist hs hsr).trans
      (σ.measure_localSpecialUnitaryTraceHaar_le v f hr' hr₁' e' hker' he' hdist' hs hsr').symm
  exact (haarMeasure_unique ν K₀).trans
    ((congrArg (· • haarMeasure K₀) hmass).trans (haarMeasure_unique ν' K₀).symm)

end Langlands.Shimura.AlgebraInvolution
