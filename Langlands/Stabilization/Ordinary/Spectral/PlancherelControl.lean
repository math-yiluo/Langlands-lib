import Langlands.Stabilization.Ordinary.Spectral.OrbitShifts
import Langlands.Stabilization.Ordinary.Spectral.ShiftEnergy
import Langlands.Stabilization.Ordinary.Spectral.ShiftOperators

/-! # A support and Plancherel criterion for the uniform real strip -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

open MeasureTheory
open scoped Classical CompactlySupported Pointwise ENNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open AdelicDiscrete DiscretePowers Multiplier

universe w u z
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace DiscretePowers

variable {V W Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] [Fintype W] {ρ : W →* V ≃ₗᵢ[ℝ] V}
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Absorb the smoothing factor in the spectral measure. Only integrability
of its squared transform is required for finiteness of the new measure. -/
theorem EnergyBound.of_laplace {H : Type*} [MeasurableSpace H] {m : Measure H}
    {v : V} {N r : ℝ} {a : V → ℂ} {g : ℕ → H → ℂ} (ha : BoundedTest ρ N a)
    {μ : Measure (V →L[ℝ] ℂ)} (hr : ∀ᵐ z ∂μ, ‖Complex.reCLM.comp z‖ ≤ r)
    (hi : Integrable (fun z => ‖laplace a z‖ ^ 2) μ)
    (he : ∀ n, (∫ x, ‖g n x‖ ^ 2 ∂m) ≤ ∫ z, ‖laplace (orbitShift ρ a v n) z‖ ^ 2 ∂μ) :
    EnergyBound ρ v r m g := by
  let d (z : V →L[ℝ] ℂ) := ENNReal.ofReal (‖laplace a z‖ ^ 2)
  refine ⟨μ.withDensity d, isFiniteMeasure_withDensity_ofReal hi.2,
    hr.filter_mono (withDensity_absolutelyContinuous μ d).ae_le, fun n => (he n).trans_eq ?_⟩
  have hd : AEMeasurable d μ := hi.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ha.laplace_orbitShift, norm_mul, mul_pow, smul_eq_mul, show (d z).toReal = _ from
    ENNReal.toReal_ofReal (sq_nonneg ‖laplace a z‖)]

variable {D : DiscreteSystem.{w} G}

/-- Actual norm-one test for one component, using the fixed central section. -/
def actedTest (x : Tests D) (i : G.Index) (P : Operators D) :
    C_c(normOneSubgroup F (G.component i).G, ℂ) :=
  ((P.preserves i).normOneAction (sectionMap D i (x i))).val

namespace Representatives

variable (Z : Representatives ρ Ω) (c : ∀ i, InfChar D i → Ω)

/-- Quadratic spectral majorization on a strip, and propagation of support
for multipliers whose radius increases at an arbitrary fixed speed. -/
def PlancherelControl (x : Tests D) : Prop :=
  ∀ i : G.Index, ∃ (r : ℝ) (μ : Measure (V →L[ℝ] ℂ)),
    (∀ᵐ z ∂μ, ‖Complex.reCLM.comp z‖ ≤ r) ∧ ∀ d : ℝ, 0 ≤ d →
    ∃ K L : Set (normOneSubgroup F (G.component i).G),
    IsCompact K ∧ (interior K).Nonempty ∧ IsCompact L ∧ ∀ (n : ℕ) (a : V → ℂ),
    BoundedTest ρ (1 + n * d) a → Integrable (fun z => ‖laplace a z‖ ^ 2) μ ∧
    ∃ P : Operators D,
      (∀ t, ScalarLaw P t (fun π => laplace a (Z.z (label c π)))) ∧
      Function.support (actedTest x i P) ⊆ K ^ (n+1) * L ∧
      (∫ g, ‖actedTest x i P g‖ ^ 2 ∂(D.component i).dg) ≤ ∫ z, ‖laplace a z‖ ^ 2 ∂μ

variable {Z c} {x : Tests D}

theorem PlancherelControl.component (h : Z.PlancherelControl c x) (i : G.Index) (v : V) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : Ω, ∃ (b : Ω → ℂ) (P : ℕ → Operators D) (C : ℝ),
      0 ≤ C ∧ b ω ≠ 0 ∧ ∀ n,
      (∀ t, ScalarLaw (P n) t (fun σ => b (label c σ) * Z.orbitSum v n (label c σ))) ∧
      (∫ g, ‖actedTest x i (P n) g‖ ∂(D.component i).dg) ≤ C * R ^ n := by
  obtain ⟨r, μ, hr, hP⟩ := h i
  obtain ⟨K, L, hK, hi, hL, hP⟩ := hP ‖v‖ (norm_nonneg _)
  obtain ⟨R, hR, hrate⟩ := integral_norm_rate (m := (D.component i).dg) ρ v r hK hi
  refine ⟨R, hR, fun ω => ?_⟩
  obtain ⟨a, ha, _, hp⟩ := exists_smoothing ρ (Z.z ω) (N := 1) one_pos
  have ha₀ : BoundedTest ρ (1 + (0 : ℕ) * ‖v‖) a := by simpa using ha
  have hint := (hP 0 a ha₀).1
  choose P hs hsup he using fun n => (hP n _ (ha.orbitShift v n)).2
  let g (n : ℕ) := ⇑(actedTest x i (P n))
  have hbound : EnergyBound ρ v r (D.component i).dg g :=
    EnergyBound.of_laplace ha hr hint he
  obtain ⟨C, hc⟩ := hrate g (fun n => (actedTest x i (P n)).continuous)
    ⟨L, hL, hsup⟩ hbound
  refine ⟨fun κ => laplace a (Z.z κ), P, max 0 C, le_max_left _ _, ?_, fun n => ⟨?_, ?_⟩⟩
  · intro hz
    change laplace a (Z.z ω) = 0 at hz
    rw [hz, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · intro t σ
    simpa only [ha.laplace_orbitShift, orbitSum] using hs n t σ
  · exact (hc n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hR.le _))

theorem PlancherelControl.shifts (h : Z.PlancherelControl c x) : Z.ShiftEstimate c x := by
  intro v
  have : Finite G.Index := G.finite
  choose R hR hP using fun i => h.component i v
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  have hr (i : G.Index) : R i ≤ M := hM ⟨i, rfl⟩
  refine ⟨M, (hR G.nonempty.some).trans_le (hr _), fun t π => ?_⟩
  obtain ⟨b, P, C, hC, hb, hp⟩ := hP π.1 (label c π)
  refine ⟨b, P, C, hb, fun n => ⟨(hp n).1 t, ?_⟩⟩
  exact (hp n).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hR _).le (hr _) _) hC)

end Representatives
end DiscretePowers

namespace DiscreteInduction.Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} {P : Parameters.{w,u,z} A}
  {size : ∀ i, P.Ω i → ℝ} {i : ι} {r : ℝ} {x y : (A.site i).Test}

/-- The original strip applies to every recursively lifted multiplier. -/
theorem Supported.lifted (h : P.Supported size i r x)
    (hl : ∀ t, ∃ b : P.Ω i → ℂ, P.Lifted b i id t x y) : P.Supported size i r y := by
  intro t ω hω
  obtain ⟨b, hb⟩ := hl t
  obtain ⟨ht, hr, he⟩ := h t ω hω
  rw [hb.trace_eq, hb.residual_eq, hb.endoscopic_eq, ht, hr, he, mul_zero]
  exact ⟨rfl, rfl, rfl⟩

theorem uniform_strip (P : Parameters.{w,u,z} A)
    {V W : ι → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℝ (V j)]
    [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
    [∀ j, Group (W j)] [∀ j, Fintype (W j)]
    {ρ : ∀ j, W j →* V j ≃ₗᵢ[ℝ] V j} (Z : ∀ j, Representatives (ρ j) (P.Ω j))
    (hpush : ∀ j c r, ∃ R, ∀ ν,
      ‖Complex.reCLM.comp ((Z (A.next j c)).z ν)‖ ≤ r →
      ‖Complex.reCLM.comp ((Z j).z (P.push j c ν))‖ ≤ R)
    (h : ∀ j a, (Z j).PlancherelControl (P.coord j) a) (i : ι) (x : (A.site i).Test) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ y : (A.site i).Test,
      (∀ t, ∃ b : P.Ω i → ℂ, P.Lifted b i id t x y) →
      P.Supported (fun j ω => ‖Complex.reCLM.comp ((Z j).z ω)‖) i r y := by
  obtain ⟨r, hr, hs⟩ := P.supported_of_shifts Z hpush (fun j a => (h j a).shifts) i x
  exact ⟨r, hr, fun _ hy => hs.lifted hy⟩

end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
