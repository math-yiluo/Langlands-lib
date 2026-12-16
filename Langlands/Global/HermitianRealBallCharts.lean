import Langlands.Global.HermitianNullBall
import Langlands.Global.HermitianBallOrbits

/-! # Matched real orbit rectangles for the two frame levels -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

open Filter Metric
open scoped _root_.Topology

section Projection
variable {D : Type} [NormedRing D] [NormedAlgebra ℝ D] [FiniteDimensional ℝ D]
    (ρ : AlgebraInvolution ℝ D) (d : D)
local notation "Y" => (D × D × D)
local notation "H" => frameUnitary ρ d
private local instance : TopologicalSpace (Module.End ℝ Y) := moduleTopology ℝ _
private local instance : IsModuleTopology ℝ (Module.End ℝ Y) := ⟨rfl⟩

/-- Projection to the orbit of a frame vector in the inverse action convention. -/
def frameBallProjection (x : Y) (g : H) : Y := (g⁻¹).val x

omit [FiniteDimensional ℝ D] in
theorem frameBallProjection_mul (x : Y) (g y : H) (hg : g.val x = x) :
    frameBallProjection ρ d x (g * y) = frameBallProjection ρ d x y := by
  unfold frameBallProjection
  rw [mul_inv_rev]
  exact congrArg (y⁻¹).val (g.val.symm_apply_eq.mpr hg.symm)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
local notation "P" => (T × D × D)
local notation "Q" => (T × D × T)

set_option maxHeartbeats 700000 in
/-- On an open frame product a section with injective orbit variation supplies
the rectangles for every homomorphism fixing the base vector. -/
theorem hasOrbitBallChart_frame [MeasurableSpace D] {G : Type} [Group G]
    (x : Y) (j : G →* H) (t : H) (f : P → H) (k : Q → H)
    (hj : ∀ g, (j g).val x = x) (hk : ∀ z, (k z).val x = x)
    (hc : IsOpenBallChart (frameBallProduct ρ d t f k))
    {M : P → Y → Y} (hf : HasFrameVariation f M) (hi : Function.Injective fun z => M z x)
    {ξ : Measure Y} {n : ℕ} {b : ℝ}
    (hv : HasBallImageVolume (fun z => (t * f z).val x) ξ n b)
    (hm : ∀ᶠ r : ℝ in 𝓝[>] 0, MeasurableSet ((fun z => (t * f z).val x) '' ball 0 r)) :
    HasOrbitBallChart j (frameBallProjection ρ d x) (fun z => (k z)⁻¹)
      (frameBallProduct ρ d t f k) ξ n b := by
  obtain ⟨A,hA,hx⟩ := hf.translate t x
  have hA' : Function.Injective A := by
    intro z w he
    rw [hx,hx] at he
    exact hi (t.val.injective he)
  refine hasOrbitBallChart_of_product (f := fun z => (t * f z)⁻¹)
    (fun z y => frameBallProjection_mul ρ d x (j z) y (hj z)) ?_ hc ?_ hv hm
    (eventually_injOn_ball_of_strict hA hA')
  · intro z y
    exact frameBallProjection_mul ρ d x (k z)⁻¹ y ((k z).val.symm_apply_eq.mpr (hk z).symm)
  · funext z
    simp only [Function.comp_apply,frameBallProjection,inv_inv]

end Projection

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable (a : rationalLevels σ)
local notation "τ" => σ.baseChange ℝ
open Filter Metric
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (e : S ≃ₗ[ℝ] σ.realSkew)
local notation "E" => (S × A × A)
local notation "b" => realLevel σ a
local notation "hb" => realLevel_symmetric σ a

local notation "w" => frameBallSkew σ e
local notation "hw" => frameBallSkew_mem σ e

variable (h : IsUnit (realLevel σ a))
local notation "t" => frameBallTranslation τ b hb h
variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "V" => (Fin r → ℝ)
local notation "F" => realLevelChart σ a c
private local instance : TopologicalSpace (Module.End ℝ X) := moduleTopology ℝ _
private local instance : IsModuleTopology ℝ (Module.End ℝ X) := ⟨rfl⟩
local notation "U" => frameUnitary τ b
local notation "K" => (S × A × S)
local notation "l" => frameBallLine σ a e h
local notation "f₀" => frameNullSection τ b hb w hw
local notation "k₁" => framePlaneParameters τ b hb w hw
local notation "R" => frameBallProduct τ b t
local notation "p" => frameBallProjection τ b

variable {u : S → frameLineGroup (σ.baseChange ℝ) (realLevel σ a)}
local notation "k₀" => frameNullParameters τ b hb w hw u
local notation "f₁" => frameUnitSection τ b hb u

set_option maxHeartbeats 1600000 in
/-- The two open frame products have a common first-order norm. Their orbit
sides have leading coefficients in the ratio of the regular determinant. -/
theorem realFrameBallCharts {G₀ G₁ : Type} [Group G₀] [Group G₁]
    (j₀ : G₀ →* U) (j₁ : G₁ →* U)
    (hj₀ : ∀ g, (j₀ g).val (0,1,0) = (0,1,0)) (hj₁ : ∀ g, (j₁ g).val (1,0,0) = (1,0,0))
    (hu : IsFrameLineVariation τ b u l) (hn : map u (𝓝 0) = 𝓝 1)
    {dx : Measure A} {dw : Measure σ.realSkew} {dy : Measure Aˣ} {dv : Measure V}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [SFinite dy] [dv.IsAddHaarMeasure]
    (hm : MeasurePreserving F (dv.prod (dx.prod (dw.prod dy))) (dx.prod (dx.prod dx))) :
    HasOrbitBallChart j₀ (p (0,1,0)) (fun z => (k₀ z)⁻¹) (R f₀ k₀)
      (frameMeasure σ a dx dw dy 0) (finrank ℝ E) (frameBallFactor σ c e dx dv) ∧
    HasOrbitBallChart j₁ (p (1,0,0)) (fun z => (k₁ z)⁻¹) (R f₁ k₁)
      (frameMeasure σ a dx dw dy a) (finrank ℝ E)
      (|LinearMap.det (LinearMap.mulLeft ℝ b)| * frameBallFactor σ c e dx dv) ∧
    map (R f₀ k₀) (𝓝 0) = map (R f₁ k₁) (𝓝 0) ∧
    ∃ q : U → K × E, HasChartNorm (R f₀ k₀) q ∧ HasChartNorm (R f₁ k₁) q := by
  have h₀ := hasRealFrameBall_nullSection σ a e h c hm
  have h₁ := hasRealFrameBall_unitSection σ a e h c hu hm
  have hi : Function.Injective w := fun _ _ he => e.injective (Subtype.ext he)
  have hl : Function.Injective l := fun _ _ he => hi ((h.unit⁻¹).isUnit.mul_left_cancel he)
  have hh := frameNullProduct_nhds τ b hb w hw h t e (fun _ => rfl) hu hn
    (fun g => (g.property (0,1,0) (0,1,0)).trans (by simp [framePair,realLevel])) h₀.nhds
  obtain ⟨hc₀,hc₁,hq⟩ := frameBallProduct_charts τ b hb w hw t hu hi hl hh
  have hv₀ := hasFrameVariation_nullSection τ b hb w hw
  have hv₁ := hasFrameVariation_unitSection τ b hb hu
  refine ⟨hasOrbitBallChart_frame τ b (0,1,0) j₀ t f₀ k₀ hj₀
      (frameNullParameters_fixed τ b hb w hw u) hc₀ hv₀ ?_ h₀.volume h₀.measurable,
    hasOrbitBallChart_frame τ b (1,0,0) j₁ t f₁ k₁ hj₁ (framePlaneParameters_fixed τ b hb w hw)
      hc₁ hv₁ ?_ h₁.volume h₁.measurable,?_,hq⟩
  · rintro ⟨z,y,x⟩ ⟨z',y',x'⟩ he
    simp [hi.eq_iff] at he
    exact Prod.ext he.2.2 (Prod.ext he.2.1 he.1)
  · rintro ⟨z,y,x⟩ ⟨z',y',x'⟩ he
    simp [hl.eq_iff] at he
    exact Prod.ext he.1 (Prod.ext ((τ).involutive.injective (h.mul_right_cancel he.2.1))
      ((τ).involutive.injective (h.mul_right_cancel he.2.2)))
  · rw [hc₀.nhds,hc₁.nhds]
    simp only [frameBallProduct,Prod.fst_zero,Prod.snd_zero,hv₀.one,hv₁.one,
      (hasFrameVariation_nullParameters τ b hb w hw hu).one,
      (hasFrameVariation_planeParameters τ b hb w hw).one]

end Langlands.Global.WeilSiegel
