import Langlands.Analysis.HolomorphicSystemDescent
import Langlands.Analysis.HolomorphicSystemRealExtension
import Langlands.Representation.RealReductive.ChamberLogarithmicSystem

/-! # Holomorphic continuation of the chamber jets -/

noncomputable section

set_option autoImplicit false

universe u v

open Set
open Langlands.Analysis
open scoped ContDiff Manifold

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local instance chamberHolomorphicNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance chamberHolomorphicNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance chamberHolomorphicExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "Δ" => P.simpleRestrictedRoots

/-- In the complex logarithmic chamber, only the real parts of the simple-root coordinates
are bounded above. -/
def complexLogarithmicChamber (I : Type u) : Set (I ⊕ Δ → ℂ) :=
  (fun w j => w (Sum.inr j)) ⁻¹' logarithmicDomain (0 : Δ → ℝ)

@[simp]
theorem mem_complexLogarithmicChamber {I : Type u} {z : I ⊕ Δ → ℂ} :
    z ∈ P.complexLogarithmicChamber I ↔ ∀ j : Δ, (z (Sum.inr j)).re < 0 :=
  Iff.rfl

theorem isOpen_complexLogarithmicChamber (I : Type u) :
    IsOpen (P.complexLogarithmicChamber I) :=
  (isOpen_logarithmicDomain _).preimage (continuous_pi fun j => continuous_apply (Sum.inr j))

theorem convex_complexLogarithmicChamber (I : Type u) :
    Convex ℝ (P.complexLogarithmicChamber I) := by
  let p : (I ⊕ Δ → ℂ) →ₗ[ℝ] (Δ → ℂ) :=
    LinearMap.pi (fun j => (LinearMap.proj (Sum.inr j) : (I ⊕ Δ → ℂ) →ₗ[ℝ] ℂ))
  change Convex ℝ (p ⁻¹' logarithmicDomain (0 : Δ → ℝ))
  exact (convex_logarithmicDomain (0 : Δ → ℝ)).linear_preimage p

variable (hP : P.IsMinimal) {I : Type u} [Fintype I] (e : Module.Basis I ℝ P.centralSplitRange)
  {f : G → ℂ} (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
  {J : Type u} [Fintype J] (c : Module.Basis J ℂ (compactTranslateSpace R f))

local notation "Axes" => I ⊕ Δ
local notation "Idx[" N "]" => BoundedSplitMonomial Axes N × J

/-- The real chamber jets extend to the complex logarithmic chamber and satisfy the
holomorphic jet system there. -/
theorem exists_holomorphic_chamberLogarithmicJets (hR : R.IsInnerType)
    (hz : IsEnvelopingCenterFiniteFunction R f) :
    ∃ (N : ℕ) (A : Axes → (Δ → ℂ) → (Idx[N] → ℂ) →L[ℂ] Idx[N] → ℂ),
      (∀ i, DifferentiableOn ℂ (A i) {z | ‖z‖ < 1}) ∧
      ∃ F ∈ holomorphicSystemSolutions (fun i w => A i (fun j => Complex.exp (w (Sum.inr j))))
        (P.complexLogarithmicChamber I),
        ∀ x : Axes → ℝ, (∀ j : Δ, x (Sum.inr j) < 0) →
          F (realCoordinateInclusion x) = P.chamberLogarithmicJets hP e hf c N x := by
  obtain ⟨N, A, hA, hs⟩ := P.exists_chamberLogarithmicJetSystem hP e hf c hR hz
  let Z (w : Axes → ℂ) : Δ → ℂ := fun j => Complex.exp (w (Sum.inr j))
  let B (i : Axes) := A i ∘ Z
  have hZ : Differentiable ℂ Z := differentiable_pi.mpr fun j =>
    Complex.differentiable_exp.comp
      (ContinuousLinearMap.proj (Sum.inr j) : (Axes → ℂ) →L[ℂ] ℂ).differentiable
  have hZU : MapsTo Z (P.complexLogarithmicChamber I) {z | ‖z‖ < 1} := by
    intro w hw
    change ‖Z w‖ < 1
    apply (pi_norm_lt_iff zero_lt_one).2
    intro j
    change ‖Complex.exp (w (Sum.inr j))‖ < 1
    rw [Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr ((P.mem_complexLogarithmicChamber.mp hw) j)
  have hB (i : Axes) : DifferentiableOn ℂ (B i) (P.complexLogarithmicChamber I) :=
    (hA i).comp hZ.differentiableOn hZU
  let a : Axes → ℝ := fun _ => -1
  have ha : realCoordinateInclusion a ∈ P.complexLogarithmicChamber I := by
    rw [P.mem_complexLogarithmicChamber]
    intro j
    simp [a]
  have hreal (x : Axes → ℝ) :
      realCoordinateInclusion x ∈ P.complexLogarithmicChamber I ↔
        ∀ j : Δ, x (Sum.inr j) < 0 := by
    simp
  let f₀ := P.chamberLogarithmicJets hP e hf c N
  have hfd (x : Axes → ℝ) (hx : realCoordinateInclusion x ∈ P.complexLogarithmicChamber I) :
      HasFDerivAt f₀
        (((systemDerivative B (realCoordinateInclusion x) (f₀ x)).restrictScalars ℝ).comp
          realCoordinateInclusion) x := by
    have h := ((P.contDiff_chamberLogarithmicJets hP e hf c N).differentiable (by simp) x).hasFDerivAt
    have heq : fderiv ℝ f₀ x =
        ((systemDerivative B (realCoordinateInclusion x) (f₀ x)).restrictScalars ℝ).comp
          realCoordinateInclusion := by
      apply ContinuousLinearMap.ext
      intro v
      simpa only [B, Z, Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', systemDerivative_apply,
        realCoordinateInclusion_apply, ← Complex.ofReal_exp, Complex.coe_smul] using
        hs x ((hreal x).mp hx) v
    exact heq ▸ h
  obtain ⟨F, hF, hmatch⟩ := exists_holomorphicSystemSolution_of_real
    (P.isOpen_complexLogarithmicChamber I) (P.convex_complexLogarithmicChamber I) hB ha hfd
  exact ⟨N, A, hA, F, hF, fun x hx => hmatch x ((hreal x).mpr hx)⟩

end Langlands.RealReductive.ParabolicPair
