import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientCutoffIntegral
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedCartanOrbitalBoundStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence

/-! # A logarithmic bound for the positive orbital cutoff integral -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory QuotientIntegration Set
open LinearHaarScaling.Internal (absE absE_ne_top absE_ne_zero)
open scoped ENNReal NNReal

universe u v

private theorem integrable_cartanOrbitalTest
    (F : Type u) [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] [T2Space F]
    {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] (x : A) (hx : x ∈ regularSet F A)
    (hC : ∀ c d : Subalgebra.centralizer F ({x} : Set A), c * d = d * c)
    (y : Subalgebra.centralizer F ({x} : Set A)) (hy : (y : A) ∈ regularSet F A)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))) [IsFiniteMeasureOnCompacts ν]
    (f : SchwartzBruhat A) :
    Integrable (fun q => f (cartanOrbitalPoint F x hC (q, y))) ν := by
  have hTransport (H : Subgroup Aˣ) (hH : H = conjugationCentralizer (y : A))
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (μ : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts μ]
      (p : LeftQuotient H → A)
      (hp : ∀ g : Aˣ, p (leftQuotientMap H g) =
        ((g⁻¹ : Aˣ) : A) * (y : A) * (g : A)) :
      Integrable (fun q => f (p q)) μ := by
    subst H
    have hEq : p = orbitalPoint (y : A) := by
      funext q
      induction q using Quotient.inductionOn with
      | h g => exact hp g
    rw [hEq]
    change Integrable ((f : A → ℂ) ∘ orbitalPoint (y : A)) μ
    rw [← orbitalIntegrand_eq_comp_orbitalPoint]
    exact regularOrbitalConvergence (F := F) (y : A) hy μ f
  exact hTransport _ ((regularCartanNeighborhood F A x hx).2 y hy).2.1.symm ν _
    (fun g => cartanOrbitalPoint_mk F x hC g y)

/-- The normalized Cartan orbital bound and logarithmic relative volume give
a logarithmic bound for the positive central quotient cutoff integral. -/
def CartanPositiveCutoffLogBoundStatement : Prop :=
  NormalizedCartanOrbitalBoundStatement.{u, v} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
      [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    ∀ x ∈ regularSet F A,
      let C := Subalgebra.centralizer F ({x} : Set A)
      let H := conjugationCentralizer x
      let Q := Aˣ ⧸ Subgroup.center Aˣ
      ∀ (_hC : ∀ c d : C, c * d = d * c)
        [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        [MeasurableSpace Q] [BorelSpace Q]
        (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.Regular] [μG.IsMulRightInvariant]
        (μH : Measure H) [μH.IsHaarMeasure] [μH.Regular] [μH.IsMulRightInvariant]
        (νH : Measure (LeftQuotient H)), IsCompatible H μG μH νH →
      ∀ (νQ : Measure Q) [νQ.IsHaarMeasure] (f : SchwartzBruhat A),
      ∃ (M : ℝ) (m : ℕ), 0 ≤ M ∧ ∀ y : C, (y : A) ∈ regularSet F A →
      ∀ (r : ℝ), 1 ≤ r → ∀ (S : Set Q), MeasurableSet S →
        S ⊆ QuotientGroup.mk '' unitNormCutoff r → ∀ w : Aˣ,
          (∫ q in S, ‖f (centralQuotientConjugation F q
            (conjugationHomeomorph w (y : A)))‖ ∂νQ) ≤
            M * (1 + Real.log ((r * Langlands.Archimedean.unitHeight w) ^ 2)) ^ m /
              Real.sqrt (absE (adjointEta F (y : A))).toReal

set_option maxHeartbeats 950000 in
theorem cartanPositiveCutoffLogBound : CartanPositiveCutoffLogBoundStatement.{u, v} := by
  classical
  intro hNorm F _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro A _ _ _ _ _ _ _ x hx C H Q hC _ _ _ _ μG _ _ _ μH _ _ _ νH hνH νQ _ f
  let Z := Subgroup.center Aˣ
  let R := Z.subgroupOf H
  let : MeasurableSpace (LeftQuotient R) := borel _
  let : BorelSpace (LeftQuotient R) := ⟨rfl⟩
  have : νH.Regular := hνH.regular
  have : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  have hH : IsClosed (H : Set Aˣ) := by
    have hEq : (H : Set Aˣ) = {g : Aˣ | (g : A) * x = x * (g : A)} :=
      Set.ext (mem_conjugationCentralizer_iff x)
    rw [hEq]
    exact isClosed_eq (Units.continuous_val.mul_const x) (continuous_const.mul Units.continuous_val)
  have hle : Z ≤ H := fun g hg =>
    (mem_conjugationCentralizer_iff x g).2 (commute_of_mem_center_units F g hg x)
  obtain ⟨c, νR, hreg, hInv, hCutoff⟩ :=
    centralQuotientCutoffIntegral H hH hle μG μH νH hνH νQ
  obtain ⟨L, m, hL, hVolume⟩ := cartanRelativeCutoffVolume F A x hx νR hInv
  let fAbs : SchwartzBruhat A :=
    ⟨fun a => (‖f a‖ : ℂ), f.locallyConstant.comp (fun z : ℂ => (‖z‖ : ℂ)),
      f.hasCompactSupport.norm.comp_left Complex.ofReal_zero⟩
  obtain ⟨b, hb, hOrb⟩ := hNorm F A x hx hC μG μH νH hνH fAbs
  refine ⟨(c : ℝ) * L * b, m, by positivity, ?_⟩
  intro y hy r hr S hS hSub w
  let p (q : LeftQuotient H) := cartanOrbitalPoint F x hC (q, y)
  let G (q : LeftQuotient H) := ‖f (p q)‖
  let GQ (q : Q) := ‖f (centralQuotientConjugation F q (conjugationHomeomorph w (y : A)))‖
  have hG : Continuous G := (f.continuous.comp ((continuous_cartanOrbitalPoint F x hC).comp
    (continuous_id.prodMk continuous_const))).norm
  have hGQ : Continuous GQ := (f.continuous.comp ((continuous_centralQuotientConjugation F).comp
    (continuous_id.prodMk continuous_const))).norm
  have hGInt : Integrable G νH := (integrable_cartanOrbitalTest F x hx hC y hy νH f).norm
  have hEq (q : Q) : G (centralQuotientProjection hle ((q * (w : Q))⁻¹)) = GQ q := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    change ‖f (cartanOrbitalPoint F x hC
      (centralQuotientProjection hle (((u : Q) * (w : Q))⁻¹), y))‖ = _
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, centralQuotientProjection_mk]
    change ‖f (conjugationHomeomorph (u * w) y)‖ = _
    rw [conjugationHomeomorph_mul]
    rfl
  let s := Real.sqrt (absE (adjointEta F (y : A))).toReal
  have hs : 0 < s := Real.sqrt_pos.2 (ENNReal.toReal_pos (absE_ne_zero hy) (absE_ne_top _))
  have hInt : (∫ q, G q ∂νH) ≤ b / s := by
    have hp := hOrb y hy
    change s * ‖∫ q, (G q : ℂ) ∂νH‖ ≤ b at hp
    have hn : 0 ≤ ∫ q, G q ∂νH := integral_nonneg fun _ => norm_nonneg _
    rw [integral_complex_ofReal, Complex.norm_of_nonneg hn] at hp
    exact (le_div_iff₀ hs).2 (by simpa only [mul_comm] using hp)
  let R₀ := (r * Langlands.Archimedean.unitHeight w) ^ 2
  have hR₀ : 1 ≤ R₀ := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hr (Langlands.Archimedean.one_le_unitHeight w))
  have hLog : 0 ≤ 1 + Real.log R₀ := add_nonneg zero_le_one (Real.log_nonneg hR₀)
  have hLP : 0 ≤ L * (1 + Real.log R₀) ^ m := mul_nonneg hL (pow_nonneg hLog _)
  have hMaj : (∫⁻ q in S, ENNReal.ofReal (GQ q) ∂νQ) ≤
      ENNReal.ofReal ((c : ℝ) * L * b * (1 + Real.log R₀) ^ m / s) := by
    have hI := hCutoff (fun q => ENNReal.ofReal (G q)) hG.measurable.ennreal_ofReal r hr S hS hSub w
    simp_rw [hEq] at hI
    rw [← ofReal_integral_eq_lintegral_ofReal hGInt (Filter.Eventually.of_forall fun _ =>
      norm_nonneg _)] at hI
    calc
      _ ≤ _ := hI
      _ ≤ ((c : ℝ≥0∞) * ENNReal.ofReal (L * (1 + Real.log R₀) ^ m)) *
          ENNReal.ofReal (b / s) :=
        mul_le_mul' (mul_le_mul_right (hVolume R₀ hR₀) _) (ENNReal.ofReal_le_ofReal hInt)
      _ = _ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c),
          ← ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg c) hLP)]
        congr 1
        ring
  have hNonneg : 0 ≤ (c : ℝ) * L * b * (1 + Real.log R₀) ^ m / s :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hLog _)) hs.le
  change (∫ q in S, GQ q ∂νQ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hGQ.measurable.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMaj).trans_eq (ENNReal.toReal_ofReal hNonneg)

end Langlands.HarmonicAnalysis.UnitConjugation
