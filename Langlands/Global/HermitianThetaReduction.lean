import Langlands.Global.HermitianThetaComparison

/-! # Hermitian mass comparison by theta and quadratic phase identities -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)

local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)

variable {Y I G : Type*} [MeasurableSpace Y] [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- The Fourier generator and rational unipotent generators. -/
def frameGenerators (w : G) (n : Dual ℚ B → G) : Set G := insert w (Set.range n)

private theorem phaseIntegralSeries_smul {V : Type*} [MeasurableSpace V]
    (μ : Measure V) (q : I → V → Circle) (Φ : V → ℂ) (z : ℂ) :
    phaseIntegralSeries μ q (z • Φ) = z • phaseIntegralSeries μ q Φ := by
  simp only [phaseIntegralSeries, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    tsum_mul_left, mul_add]

omit [Module.Finite ℚ B] in
private theorem norm_discrepancy_smul (c : ℝ) (Φ : Z → ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (z • Φ)‖ =
      ‖adelicFrameDiscrepancy σ a dx dw dy ν m c Φ‖ := by
  simp only [adelicFrameDiscrepancy, Pi.smul_apply, integral_smul, ← smul_sub, norm_smul, hz, one_mul]

set_option maxHeartbeats 2400000 in
/-- A rank one comparison criterion using the orbital identities on the test orbit,
Poisson summation, and a reduction cover for the two types of generators. -/
theorem masses_eq_of_thetaReduction [IsSimpleRing B] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] [Submodule.IsLattice ℚ L] [∀ i, SFinite (ν i)]
    (hσ : σ.IsSecondKind) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (hm : ∀ i, 0 ≤ m i) (c : ℝ) (hc : 0 < c)
    (hg : ∀ P : Submodule ℤ B, Submodule.IsLattice ℚ P →
      (frameMeasureSum σ a dx dw dy P ν (fun _ => c)).HasTemperateGrowth)
    (Γ : AddSubgroup Z) [Countable Γ] (η : Measure Y) [IsFiniteMeasure η]
    (T : Y → Z ≃ᵐ Z) (μ : Measure Z) (b : Z → Z → Circle) (q : I → Z → Circle)
    (hT : ∀ γ : Γ, Measurable fun y => T y γ)
    (hiso : ∀ᵐ y ∂η, MeasurePreserving (T y) μ μ ∧ ∀ x z, b (T y x) (T y z) = b x z)
    (hadd : ∀ᵐ y ∂η, ∀ γ δ : Γ, T y ((γ : Z) - δ) = T y γ - T y δ)
    (he : puncturedThetaMeasure Γ η T = adelicFrameMeasure σ a dx dw dy ν m)
    (w : G) (n : Dual ℚ B → G) (C : Set G) (hC : IsCompact C)
    (τ : ℝ → G) (d : ℝˣ → Dual ℝ A → G)
    (hcover : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure (frameGenerators w n),
      ∃ r : ℝ, 1 ≤ r ∧ ∃ k ∈ C, d t u = γ * (τ r * k))
    (F : SchwartzMap X ℂ → G → Z → ℂ)
    (hF : ∀ φ, LocallyFrameBoxDominated (F φ) univ) (hFm : ∀ φ g, Measurable (F φ g))
    (hd : ∀ φ, ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, F φ (d t u) =
      adelicFrameModulation σ a u 0 (adelicFrameDilation σ t (frameBoxTest L φ)))
    (hτ : ∀ φ r, 1 ≤ r → ∀ k ∈ C, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (τ r * k) = z • adelicFrameDilation σ r (F φ k))
    (hw : ∀ φ g, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (w * g) = z • phaseFourier μ b (F φ g))
    (hn : ∀ φ u g, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (n u * g) =
      z • adelicFrameModulation σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af) (F φ g))
    (hp : ∀ φ g, ∀ᵐ y ∂η, HasSum (fun γ : Γ => phaseFourier μ b (F φ g ∘ T y) γ)
      (∑' γ : Γ, F φ g (T y γ)))
    (hQ : ∀ φ g, quadraticPhaseSeries μ q (phaseFourier μ b (F φ g)) = quadraticPhaseSeries μ q (F φ g))
    (hE : ∀ φ g, (∫ x, F φ g x ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => c)) =
      η.real univ • phaseIntegralSeries μ q (F φ g)) : m a = c ∧ m 0 = c := by
  have hg' : ∀ P : Submodule ℤ B, Submodule.IsLattice ℚ P →
      (frameMeasureSum σ a dx dw dy P ν m).HasTemperateGrowth := fun P hP =>
    frameMeasureSum_hasTemperateGrowth_of_theta σ a dx dw dy P ν m hν Γ η T hT hadd he hc (hg P hP)
  refine masses_eq_of_frameReduction σ a dx dw dy L ν m c hσ hν hg' hg h1 ha hz hfa hfz hm hc.le
    (frameGenerators w n) C hC τ d hcover F (fun φ k _ => hF φ k (mem_univ _)) ?_ hτ ?_
  · intro φ t ht u
    rw [hd φ t ht, adelicFrameModulation_box]
  intro φ s hs g
  rcases hs with hs | ⟨u, rfl⟩
  · change s = w at hs
    subst s
    obtain ⟨z, hz', hzw⟩ := hw φ g
    have h0 : ∀ᵐ y ∂η, T y 0 = 0 := hadd.mono fun y hy => by simpa using hy 0 0
    have hΦ := isFrameBoxDominated_of_local (F φ) (hF φ) g (hFm φ g)
    have hΦ' := isFrameBoxDominated_of_local (F φ) (hF φ) (w * g) (hFm φ _)
    rw [hzw] at hΦ' ⊢
    rw [norm_discrepancy_smul σ a dx dw dy ν m c _ z hz']
    apply congrArg norm
    refine adelicFrameDiscrepancy_fourier σ a dx dw dy ν m Γ η T μ b q hT hiso h0 he hg' c _ hΦ
      (isFrameBoxDominated_of_phase _ z hz' hΦ') (hp φ g) (hQ φ g) (hE φ g) ?_
    have h := hE φ (w * g)
    rw [hzw, phaseIntegralSeries_smul, smul_comm (η.real univ) z] at h
    simp only [Pi.smul_apply, integral_smul] at h
    exact smul_right_injective ℂ (norm_ne_zero_iff.mp (hz'.trans_ne one_ne_zero)) h
  · obtain ⟨z, hz', hzn⟩ := hn φ u g
    rw [hzn, norm_discrepancy_smul σ a dx dw dy ν m c _ z hz',
      adelicFrameDiscrepancy_modulation σ a dx dw dy ν m c hν]

end Langlands.Global.WeilSiegel
