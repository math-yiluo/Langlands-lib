import Langlands.Endoscopy.Generic.TwistedChartTransfer
import Langlands.Endoscopy.Generic.TwistedOrbitalDescentProof
import Langlands.Endoscopy.Generic.TwistedIsolationProof

/-! # Matching on small dilates by twisted orbital descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange Filter
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x i r f z

private theorem ChartOrbit.transport {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {X : Type x} [TopologicalSpace X] [MulAction H X] {e : OpenPartialHomeomorph X H}
    (p : ChartOrbit ν e) {φ : SchwartzBruhat X} {b : SchwartzBruhat H} (ht : InChart e φ b) :
    HasCompactSupport (twistedOrbitFunction (MonoidHom.id H) p.m b) ∧
      orbitalIntegral p.m p.quotient b = p.eval φ := by
  have he : twistedOrbitFunction (MonoidHom.id H) p.m b = (φ : X → ℂ) ∘ p.orbit := by
    funext q
    induction q using Quotient.inductionOn with
    | h j =>
      rw [Function.comp_apply, p.orbit_mk, twistedOrbitFunction_mk]
      change b (j⁻¹ * p.m * j) = φ (j⁻¹ • p.ξ)
      by_cases hj : j⁻¹ • p.ξ ∈ e.source
      · rw [← p.equivariant j hj, ht.2.2 _ hj]
      have h1 : φ (j⁻¹ • p.ξ) = 0 := Classical.byContradiction fun h => hj (ht.1 h)
      have h2 : b (j⁻¹ * p.m * j) = 0 := Classical.byContradiction fun h => hj ((p.domain j).mpr (ht.2.1 h))
      rw [h1, h2]
  rw [orbitalIntegral, twistedOrbitalIntegral, he]
  exact ⟨φ.hasCompactSupport.comp_isClosedEmbedding p.closed, rfl⟩

private theorem sqrt_ratio (δ τ : ℝ) (hd : 0 < δ) :
    ((Real.sqrt δ * Real.sqrt τ : ℝ) : ℂ) * (δ : ℂ)⁻¹ = ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [← div_eq_mul_inv, div_eq_div_iff hd.ne' (Real.sqrt_pos.mpr hd).ne',
    mul_right_comm, ← pow_two, Real.sq_sqrt hd.le, mul_comm]

set_option maxHeartbeats 800000 in
theorem twistedChartTransfer : TwistedChartTransferStatement.{g,h,x,i,r,f,z} := by
  intro G _ _ _ _ _ _ _ H _ _ _ _ _ _ _ μ _ _ _ ν _ θ ι V δ τ c P u F _ _ _ _ X _ _ _ _ _ _
    e t k I T o κ Z _ U φ w hθ hi hf hu hd he ht hT hcomp R d hmatch
  filter_upwards [GermDilation.small ht k φ (e.open_source.mem_nhds he), hmatch] with n hn hsum
  obtain ⟨b, hb⟩ := GermDilation.transport e (R n) hn
  rw [tensorLift, chartTransport_eq hb]
  have hdesc := twistedOrbitalDescent μ ν θ ι V δ P u b hθ hi hf
  intro i
  rw [LinearMap.smul_apply, smul_eq_mul, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hc := hcomp i r
  have hnorm := hT i r
  cases hor : o i r with
  | none =>
    rw [hor] at hc
    rw [hdesc.2 (T.rep i r) _ hc, mul_zero]
    simp
  | some p =>
    rw [hor] at hc
    obtain ⟨hm, hr, hfac, a, ha, hpres⟩ := hc
    obtain ⟨hs, ho⟩ := p.transport hb
    rw [hr] at hnorm ⊢
    rw [hfac, hdesc.1 p.m hm _ p.central _ p.quotient a hnorm p.normalized ha hpres hs, hu,
      one_mul, ho]
    change c * ((Real.sqrt τ / Real.sqrt δ : ℝ) : ℂ) * (κ i r * p.eval (R n)) = _
    rw [← sqrt_ratio δ τ hd]
    ring

end Langlands.Endoscopy.Generic
