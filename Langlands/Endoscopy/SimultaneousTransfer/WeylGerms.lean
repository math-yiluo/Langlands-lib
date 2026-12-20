import Langlands.Endoscopy.SimultaneousTransfer.GermExpansion
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace Langlands.Endoscopy.SimultaneousTransfer.LieFourier
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe u v w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [ContinuousSMul F V] [MeasurableSpace V] [BorelSpace V]
  {E : Type w} [AddCommGroup E] [Module ℂ E] (P : LieFourier F V E)
  (I : Type z) [MeasurableSpace I]

/-- A Weyl disintegration on the complement of the elliptic open set.
The kernel measures live on the vector space, with the orbit maps absorbed. -/
structure OrbitDecomposition where
  ell : Set V
  isOpen : IsOpen ell
  cuspidal : SchwartzBruhat.supportedIn ell ≤ P.cusp
  base : Measure I
  orbit : Kernel I V
  weyl : P.μ.measure.restrict ellᶜ = orbit ∘ₘ base
  weight : I → V → ℂ
  vanish : ∀ f : P.cusp, ∀ᵐ i ∂base, (∫ x, weight i x * f.val x ∂orbit i) = 0

namespace OrbitDecomposition
variable {P I} (W : P.OrbitDecomposition I)

/-- A Fourier density on the full space with prescribed variation on almost
every nonelliptic orbit. -/
def Represents (L : Module.Dual ℂ P.cusp) (d : V → ℂ) : Prop :=
  LocallyIntegrable d P.μ.measure ∧
  (∀ f : P.cusp, L (P.hat f) = ∫ x, d x * f.val x ∂P.μ.measure) ∧
  ∀ᵐ i ∂W.base, ∃ c : ℂ, ∀ᵐ x ∂W.orbit i, d x = c * W.weight i x

theorem mem_densities {L : Module.Dual ℂ P.cusp} {d : V → ℂ} (h : W.Represents L d) :
    L ∈ P.densities W.ell := by
  have : T2Space V := t2Space_of_finiteDimensional F V
  refine ⟨d, fun f => ?_⟩
  have hi : Integrable (fun x => d x * f.val x) P.μ.measure :=
    h.1.integrable_smul_right_of_hasCompactSupport f.val.continuous f.val.hasCompactSupport
  refine ⟨hi.integrableOn, ?_⟩
  have hz : (∫ x in W.ellᶜ, d x * f.val x ∂P.μ.measure) = 0 := by
    have hc : Integrable (fun x => d x * f.val x) (P.μ.measure.restrict W.ellᶜ) :=
      hi.integrableOn
    rw [W.weyl, Measure.comp_eq_comp_const_apply] at hc ⊢
    rw [Kernel.integral_comp hc, Kernel.const_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [h.2.2, W.vanish f] with i he hv
    obtain ⟨c, he⟩ := he
    calc
      _ = ∫ x, c * (W.weight i x * f.val x) ∂W.orbit i := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        exact (congrArg (· * f.val x) hx).trans (mul_assoc _ _ _)
      _ = 0 := by rw [integral_const_mul, hv, mul_zero]
  rw [h.2.1 f, ← integral_add_compl W.isOpen.measurableSet hi, hz, add_zero]

/-- A local expansion of the germ in distributions whose span is preserved
by a contracting dilation. -/
structure Expansion where
  n : ℕ
  orbital : Fin n → Module.Dual ℂ P.cusp
  density : ∀ i, ∃ d, W.Represents (orbital i) d
  s : Fˣ
  tendsto : Tendsto (fun m : ℕ => (↑(s ^ m) : F)) atTop (𝓝 0)
  homogeneous : ∀ i, ∃ c : Fin n → ℂ, ∀ f : P.cusp,
    orbital i (P.scale s f) = ∑ j, c j * orbital j f
  U : Set V
  neighborhood : U ∈ 𝓝 (0 : V)
  germ : Fin n → E
  local_eq : ∀ f : P.cusp, Function.support f.val ⊆ U →
    P.J f = ∑ i, orbital i f • germ i

namespace Expansion
variable {W} (A : W.Expansion)

theorem scale_vanish (f : P.cusp) (hf : ∀ i, A.orbital i f = 0) (m : ℕ) :
    ∀ i, A.orbital i (P.scale (A.s ^ m) f) = 0 := by
  induction m with
  | zero =>
    have h : P.scale (A.s ^ 0) f = f := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change f.val ((A.s ^ 0)⁻¹ • x) = f.val x
      rw [pow_zero, inv_one, one_smul]
    rwa [h]
  | succ m ih =>
    intro i
    have h : P.scale (A.s ^ (m + 1)) f = P.scale A.s (P.scale (A.s ^ m) f) := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change f.val ((A.s ^ (m + 1))⁻¹ • x) = f.val ((A.s ^ m)⁻¹ • A.s⁻¹ • x)
      rw [pow_succ', mul_inv_rev, mul_smul]
    obtain ⟨c, hc⟩ := A.homogeneous i
    rw [h, hc]
    simp only [ih, mul_zero, Finset.sum_const_zero]

theorem detect (f : P.cusp) (hf : ∀ i, A.orbital i f = 0) : P.J f = 0 := by
  obtain ⟨m, hm⟩ := (EllipticDensity.contract A.s A.tendsto f.val A.neighborhood).exists
  apply P.injective (A.s ^ m)
  rw [P.onGerms_apply, map_zero, A.local_eq _ hm]
  simp only [A.scale_vanish f hf, zero_smul, Finset.sum_const_zero]

/-- Global detection and elliptic density from local expansion and disintegration. -/
def toGermExpansion : P.GermExpansion where
  ell := W.ell
  isOpen := W.isOpen
  cuspidal := W.cuspidal
  n := A.n
  orbital := A.orbital
  detect := A.detect
  density i := W.mem_densities (A.density i).choose_spec

end Expansion
end OrbitDecomposition
end Langlands.Endoscopy.SimultaneousTransfer.LieFourier
