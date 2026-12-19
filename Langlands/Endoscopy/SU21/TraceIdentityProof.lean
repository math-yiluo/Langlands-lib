import Langlands.Endoscopy.SU21.TraceIdentity
import Langlands.Endoscopy.SU21.TraceFourierProof
import Langlands.Endoscopy.TateStripProof
import Langlands.LocalFactor.Abelian.ZetaEulerTest
import Mathlib.Analysis.Complex.Convex

/-! # Tate factors and the trace-zero integral in AGIKMS, Lemma 2.7.2 -/

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open scoped Topology

namespace Langlands.Endoscopy

universe u v

namespace TateRecovery

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

local notation "Character" => @Quasicharacter F.Carrier _ T.topology
local notation "AddCharF" => @UnitaryAdditiveCharacter F.Carrier _ T.topology
local notation "HaarF" => @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)

/-- In the half-plane to the left of the reflected Euler poles, the ordinary
Tate expression for a unitary character is analytic, even at zeros. -/
theorem analyticAt_tateGamma (χ : Character) (ψ : AddCharF) (μ : HaarF)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (s : ℂ) (hs : s.re < 1) :
    AnalyticAt ℂ (tateGamma T χ ψ μ) s := by
  let := T.topology
  let := borel F.Carrier
  have hε : AnalyticAt ℂ (epsilon T χ ψ μ.measure) s :=
    (epsilonAt_differentiable T (uniformizerUnit T) χ ψ.toAddChar μ.measure
      (T.multiplicativeConductor χ) (T.additiveConductor ψ)).analyticAt s
  have hdual : ConvergesAt T (uniformizerUnit T) χ⁻¹ (1 - s) := by
    apply SU21.TraceFourierProof.convergesAt_uniformizer T χ⁻¹
    · intro a
      rw [quasicharacter_inv_coe, norm_inv, hχ, inv_one]
    · simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hs
  have hL : AnalyticAt ℂ (lFactor T χ⁻¹) (1 - s) :=
    analyticAt_lFactorAt_of_regular T _ _ _ _ (regularPoint_of_convergesAt T _ _ _ _ hdual)
  have hinv : AnalyticAt ℂ (fun z => (lFactor T χ z)⁻¹) s := by
    by_cases ha : T.multiplicativeConductor χ = 0
    · simp only [lFactor, lFactorAt, ha, ite_true, inv_inv]
      exact analyticAt_euler_denominator T _ _ s
    · simp only [lFactor, lFactorAt, ha, ite_false, inv_one]
      exact analyticAt_const
  change AnalyticAt ℂ (fun z => epsilon T χ ψ μ.measure z * lFactor T χ⁻¹ (1 - z) /
    lFactor T χ z) s
  simp only [div_eq_mul_inv]
  exact (hε.mul (hL.comp (f := fun z => 1 - z) (by fun_prop))).mul hinv

/-- Choose a test with nonzero zeta integral on which to apply the functional equation. -/
private theorem tateStrip_test (χ : Character) (ψ : AddCharF) (μ : HaarF)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (s : ℂ) (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ μ → tateGamma T χ ψ μ s ≠ 0 ∧
      ∃ φ : SchwartzBruhat F.Carrier, zeta T μ.measure φ χ s ≠ 0 ∧
        zeta T μ.measure (fourierTransform ψ μ φ) χ⁻¹ (1 - s) =
          tateGamma T χ ψ μ s * zeta T μ.measure φ χ s := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro hμ
  obtain ⟨hreg, _, hγ, hfe⟩ := tateStrip F T χ ψ μ s hχ hμ hs₀ hs₁
  obtain ⟨⟨φ, hφ⟩, hZ⟩ := test_function_euler T _ (uniformizerUnit_ord T) χ _
    ((conductorAt_iff T χ _).mpr rfl) μ
  refine ⟨hγ, φ, ?_, (hfe φ).2.2⟩
  rw [funext hφ, hZ s (SU21.TraceFourierProof.convergesAt_uniformizer T χ hχ hs₀)]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (haar_integer_units_masses T μ).2.1.ne')
    (lFactorAt_ne_zero_of_regular T _ _ _ _ hreg.1)

end TateRecovery

namespace SU21

/-- Continue the product across the whole half-plane before dividing. -/
private theorem continue_line_identity (A P G H : ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A {s | s.re < 1 / 2})
    (hP : AnalyticOnNhd ℂ P {s | s.re < 1 / 2})
    (hG : AnalyticOnNhd ℂ G {s | s.re < 1 / 2})
    (hH : AnalyticOnNhd ℂ H {s | s.re < 1 / 2})
    (hstrip : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      H s ≠ 0 ∧ A s * H s = P s * G s) (s : ℂ) (hs : s.re < 1 / 2) :
    (H s ≠ 0 → A s = P s * (G s / H s)) ∧
      ∀ᶠ t in 𝓝[≠] s, H t ≠ 0 ∧ A t = P t * (G t / H t) := by
  let D := {z : ℂ | z.re < 1 / 2}
  have hD : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  have hconn : IsPreconnected D := (convex_halfSpace_re_lt _).isPreconnected
  have h₀ : 0 < (1 / 4 : ℂ).re := by norm_num
  have h₁ : (1 / 4 : ℂ) ∈ D := by norm_num [D]
  have hprod : Set.EqOn (A * H) (P * G) D := by
    apply (hA.mul hH).eqOn_of_preconnected_of_eventuallyEq (hP.mul hG) hconn h₁
    filter_upwards [hD.mem_nhds h₁,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h₀] with z hz hz'
    exact (hstrip z hz' hz).2
  have hquot (z : ℂ) (hz : z ∈ D) (hne : H z ≠ 0) : A z = P z * (G z / H z) := by
    rw [← mul_div_assoc, eq_div_iff hne]
    exact hprod hz
  have hne : ∀ᶠ z in 𝓝[≠] s, H z ≠ 0 := by
    refine (hH s hs).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hz => ?_
    exact (hstrip _ h₀ h₁).1 (hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hs hz h₁)
  refine ⟨hquot s hs, ?_⟩
  filter_upwards [hne, mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hs)] with z hz hzD
  exact ⟨hz, hquot z hzD hz⟩

private theorem cancel_tests {a b c d x y A G H : ℂ}
    (ha : a ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hab : a * b = c)
    (h : a * x * A * (H * y) = d * c * y * (G * x)) : A * H = d * b * G := by
  apply mul_left_cancel₀ (mul_ne_zero ha (mul_ne_zero hx hy))
  calc
    a * (x * y) * (A * H) = a * x * A * (H * y) := by ring
    _ = d * c * y * (G * x) := h
    _ = a * (x * y) * (d * b * G) := by rw [← hab]; ring

open TateRecovery

/-- AGIKMS Lemma 2.7.2, including the punctured germ at every zero of the
extension-field gamma factor. -/
theorem traceIdentity {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    TraceIdentityStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace E.Carrier := ⟨rfl⟩
  intro _ ψ dx dy dz hdx hdy hdz χ hχ χ₀ two γE γF R s hs
  let P := fun s : ℂ => (χ two : ℂ) * absPower two (s - 1 / 2)
  have hχ₀ : ∀ a, ‖(χ₀ a : ℂ)‖ = 1 := fun a =>
    hχ (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom a)
  have hconv := traceConvergenceStatement F.Carrier E.Carrier dy χ hχ
  refine ⟨(hconv s hs).1, (hconv s hs).2, ?_⟩
  refine continue_line_identity (lineIntegral dy χ) P (fun t => γF (2 * t)) γE
    (fun t ht => (hconv t ht).2) ?_ ?_ ?_ ?_ s hs
  · intro t _
    unfold P absPower
    fun_prop
  · intro t ht
    change t.re < 1 / 2 at ht
    have ht' : (2 * t).re < 1 := by
      simp [Complex.mul_re]
      linarith
    exact (analyticAt_tateGamma TF χ₀ ψ dx hχ₀ _ ht').comp (f := fun z => 2 * z) (by fun_prop)
  · intro t ht
    change t.re < 1 / 2 at ht
    exact analyticAt_tateGamma TE χ _ _ hχ t (by linarith)
  · intro t ht₀ ht₁
    have hre : (2 * t).re = 2 * t.re := by simp [Complex.mul_re]
    obtain ⟨_, φ, hφ, hF⟩ := tateStrip_test TF χ₀ ψ dx hχ₀ (2 * t)
      (by linarith) (by linarith) hdx
    obtain ⟨hγ, ϕ, hϕ, hE⟩ := tateStrip_test TE χ (TF.traceCharacter TE ψ) dz hχ t
      ht₀ (by linarith) hdz
    refine ⟨hγ, ?_⟩
    have h := traceFourier F E TF TE ψ dx dy dz hdx hdy hdz χ hχ t ht₀ ht₁ φ ϕ
    dsimp only at h
    rw [hE, hF] at h
    have htwo : absPower two (1 / 2) * absPower two (t - 1 / 2) = absPower two t := by
      unfold absPower
      rw [← Complex.exp_add]
      congr 1
      ring
    exact cancel_tests (Complex.exp_ne_zero _) hφ hϕ htwo h

end SU21
end Langlands.Endoscopy
