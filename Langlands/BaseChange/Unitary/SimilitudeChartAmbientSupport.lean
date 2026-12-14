import Langlands.BaseChange.Unitary.SimilitudeChartQuotientMeasureProof
import Langlands.BaseChange.Unitary.SimilitudeChartNormFibreProof
import Langlands.BaseChange.Unitary.SimilitudeChartNormUnits
import Langlands.BaseChange.Unitary.SimilitudeChartTorus
import Langlands.BaseChange.Unitary.SimilitudeRelativeProducts

/-! # Scalar norm obstruction for the ambient twisted sum -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

open MeasureTheory Langlands.TraceFormula Langlands.QuotientIntegration Langlands.HarmonicAnalysis
namespace Langlands.BaseChange.Unitary.SimilitudeChartDatum
open RelativeProduct
attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace scF scL haarF haarL

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)
  (c : ChartMultiplierConstraint)

variable [Fintype I] [Nonempty I] [DecidableEq I]

/-- Relative orbital families whose twisted representatives belong to the chart whenever
there is a compatible scalar norm. -/
structure ChartFamilies (γ : D.J₀ c) (hγ : D.IsRegular γ.val)
    (μ : ∀ i, Measure ((D.relative i).base.centralizer (γ.val i))) where
  localFamilies : ∀ i, (D.relative i).StableFamilies (hγ i) (μ i)
  inChart : D.ScalarNormCondition c γ → ∀ k, ((twisted localFamilies).reps.rep k).val ∈ D.Jₑ c

omit [Nonempty I] in
theorem nonempty_chartFamilies (γ : D.J₀ c) (hγ : D.IsRegular γ.val)
    (μ : ∀ i, Measure ((D.relative i).base.centralizer (γ.val i))) [∀ i, (μ i).IsHaarMeasure] :
    Nonempty (D.ChartFamilies c γ hγ μ) := by
  by_cases h : D.ScalarNormCondition c γ
  · obtain ⟨b,⟨⟨x,hx⟩,hb⟩,hn⟩ := h
    choose r hr using fun i => (D.relative i).exists_stableFamilies_multiplier (hγ i) (μ i) (b i)
      ⟨x i,congrFun hx i⟩ (congrFun hn i)
    refine ⟨r, fun _ k => ?_⟩
    change RelativeProduct.νₑ D.relative _ ∈ D.Cₑ c
    rw [twisted_multiplier r b hr]
    exact hb
  · exact ⟨fun i => Classical.choice ((D.relative i).nonempty_stableFamilies (hγ i) (μ i)),
      fun hh => (h hh).elim⟩

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem scalarNorm_level {k : D.Pₑ} (hk : k ∈ D.Kₑ) :
    D.scalarNorm (D.νₑ k) ∈ D.K₀.map D.ν₀ := by
  apply (D.extendScalars_mem_map_Kₑ_iff _).mp
  exact ⟨fun i => (D.relative i).norm (k i), fun i _ => (D.relative i).norm_mem_K (hk i trivial),
    funext fun i => (D.relative i).norm_multiplier (k i)⟩

omit [Fintype I] [DecidableEq I] in
theorem scalarNormCondition_of_support {γ : D.J₀ c} {δ : D.Pₑ} (hδ : δ ∈ D.ambientNormFibre γ.val)
    {φ : SchwartzBruhat (D.Jₑ c)} {b : SchwartzBruhat D.Pₑ}
    (hb : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ b) (h : b δ ≠ 0) :
    D.ScalarNormCondition c γ := by
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hb.support h)
  obtain ⟨a,ha,d,hd,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  have hQ : D.scalarNorm (D.νₑ x.val) ∈ (D.Qₑ c).map D.scalarNorm :=
    ⟨D.νₑ x.val, ⟨⟨x.val,rfl⟩, x.property⟩,rfl⟩
  have he : D.ν₀ γ.val = D.scalarNorm (D.νₑ x.val) * D.scalarNorm (D.νₑ (a*d)) := by
    rw [D.ν₀_eq_scalarNorm hδ]
    simp only [map_mul]
    ac_rfl
  have hy : D.scalarNorm (D.νₑ (a*d)) ∈ D.Q₀ c := by
    rw [← inv_mul_eq_iff_eq_mul.mpr he]
    exact (D.Q₀ c).mul_mem ((D.Q₀ c).inv_mem (D.map_scalarNorm_Qₑ_le c hQ)) ⟨⟨γ.val,rfl⟩,γ.property⟩
  unfold ScalarNormCondition
  rw [he]
  exact Subgroup.mul_mem _ hQ (D.mem_map_scalarNorm_of_multiplierOrd₀_eq_zero c hy
    (funext ((D.mem_map_ν₀_K₀_iff _).mp (D.scalarNorm_level (D.Kₑ.mul_mem ha hd)))))

theorem twisted_sum_zero {γ : D.J₀ c} (hn : ¬ D.ScalarNormCondition c γ)
    {hγ : D.IsRegular γ.val} {μ : ∀ i, Measure ((D.relative i).base.centralizer (γ.val i))}
    (r : ∀ i, (D.relative i).StableFamilies (hγ i) (μ i))
    {φ : SchwartzBruhat (D.Jₑ c)} {b : SchwartzBruhat D.Pₑ}
    (hb : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ b) : (twisted r).stableLinear b = 0 := by
  rw [ChartOrbitalFamily.stableLinear_apply]
  simp only [Langlands.Shimura.KottwitzLocal.ConjugacyRepresentatives.signedOrbitalIntegral, one_mul,
    twistedOrbitalIntegral]
  apply Finset.sum_eq_zero
  intro i _
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro z
  induction z using Quotient.inductionOn with
  | h g =>
    by_contra h
    exact hn (D.scalarNormCondition_of_support c
      (D.twistedConj_mem_ambientNormFibre ((twisted r).reps.rep i).property g) hb h)

end Langlands.BaseChange.Unitary.SimilitudeChartDatum
