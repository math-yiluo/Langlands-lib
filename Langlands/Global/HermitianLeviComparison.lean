import Langlands.Global.HermitianLeviTests
import Langlands.Global.HermitianLeviSeries

/-! # Comparison of two masses by rational reduction -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B)) (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

local notation "Γ" => frameLattice B
variable {Y : Type} [MeasurableSpace Y]
    (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)
variable (η : Measure Y)
    (U : Y → (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) ≃L[ℝ] (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B))
    (V : Y → (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B) ≃ₜ+ (Af ⊗[ℚ] B × Af ⊗[ℚ] B × Af ⊗[ℚ] B))

/-- An unfolding whose isometries commute with the rational right action. -/
def IsLinearFrameUnfolding : Prop :=
  IsFrameUnfolding σ a dx dw dy ν m η U V ∧
  ∀ (t : Bˣ) y x, splitFrameAction (U y) (V y) (adelicFrameRight t x) =
    adelicFrameRight t (splitFrameAction (U y) (V y) x)

local notation "P" => adelicFramePairing σ a
local notation "Q" => adelicFramePhase σ a
local notation "μ" => frameHaar b
variable [IsSimpleRing B] {r : ℕ} (e : Basis (Fin r) ℚ (rationalLevels σ))
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

/-- For a division algebra the rational reduction and the normalized kernel
identify the two distinguished weights of a linear unfolding. -/
theorem IsLinearFrameUnfolding.masses_eq [IsFiniteMeasure η] [dx.IsAddHaarMeasure]
    [dw.IsAddHaarMeasure] [dy.IsHaarMeasure] (hlin : IsLinearFrameUnfolding σ a dx dw dy ν m η U V)
    (hnorm : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hu : IsUnit (a : B)) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] (h1 : (1 : B) ∈ L) :
    m a = η.real univ ∧ m 0 = η.real univ := by
  obtain ⟨h,hcomm⟩ := hlin
  have : NeZero η := ⟨h.1⟩
  have : ∀ i, IsFiniteMeasureOnCompacts (ν i) := hnorm.finite_on_compacts σ a e b
  have hc : 0 < η.real univ := measureReal_univ_pos
  have hf (i) : ν i (frameBox L) ≠ ⊤ := (frameBox_compact_open L).1.measure_lt_top.ne
  have hs (x : B × B × B) (hx : x ≠ 0) (i : rationalLevels σ)
      (hi : finiteFrameValue σ a (frameExtension Af x) = finiteLevel σ i) :
      frameExtension Af x ∈ (ν i).support :=
    h.mem_support b σ a dx dw dy ν m η U V e hnorm (frameLatticeEquiv x)
      ((map_ne_zero_iff frameLatticeEquiv frameLatticeEquiv.injective).mpr hx) i hi
  obtain ⟨-, hm, hT, hi, he⟩ := h
  have hν := hnorm.ae_level σ a e b
  have hl := hnorm.kernelLimit σ a e b hu hσ hdiv hc.le
  have ht := isFrameFourierBox b σ a L hu
  have hg : ∀ N : Submodule ℤ B, Submodule.IsLattice ℚ N →
      (frameMeasureSum σ a dx dw dy N ν (fun _ => η.real univ)).HasTemperateGrowth := by
    intro N hN
    rw [← map_restrict_adelicFrameMeasure]
    exact hl.hasTemperateGrowth b σ a e hu hσ hdiv L ht N
  obtain ⟨G, _, _, _, w, n, l, C, τ, D, F, hC, hcover, horbit, hlevi⟩ :=
    hasLeviFrameTests b σ a e hu hσ hdiv L
  obtain ⟨hF,hFc,hd,hτ,hw,hn⟩ := horbit
  have hFm (φ g) : Measurable (F φ g) := (hFc φ g).measurable
  have hbox (φ g) := isFrameBoxDominated_of_local (F φ) (hF φ) g (hFm φ g)
  have hft (φ g) : Continuous (phaseFourier μ P (F φ g)) ∧
      IsFrameBoxDominated (phaseFourier μ P (F φ g)) := by
    obtain ⟨z, hz', hzw⟩ := hw φ g
    have hb := hbox φ (w * g)
    have ht := hFc φ (w * g)
    rw [hzw] at hb ht
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz']; exact one_ne_zero)
    refine ⟨?_, isFrameBoxDominated_of_phase _ z hz' hb⟩
    simpa only [inv_smul_smul₀ hz0] using ht.const_smul z⁻¹
  let T := fun y => splitFrameAction (U y) (V y)
  have hE (φ g) : (∫ x, F φ g x ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => η.real univ)) =
      η.real univ • phaseIntegralSeries μ Q (F φ g) := by
    rw [Complex.real_smul]
    exact hl.integral_eq_phase_of_box b σ a e hu hσ hdiv ht _ (hFc φ g) (hbox φ g)
      (hft φ g).1 (hft φ g).2
  have hadd : ∀ᵐ y ∂η, ∀ γ δ : Γ, T y ((γ : Z) - δ) = T y γ - T y δ :=
    Filter.Eventually.of_forall fun y γ δ => map_sub (splitFrameEquiv (U y) (V y)) _ _
  have hg' : ∀ N : Submodule ℤ B, Submodule.IsLattice ℚ N →
      (frameMeasureSum σ a dx dw dy N ν m).HasTemperateGrowth := fun N hN =>
    frameMeasureSum_hasTemperateGrowth_of_theta σ a dx dw dy N ν m hν Γ η T hT hadd he hc (hg N hN)
  refine masses_eq_of_frameReduction σ a dx dw dy L ν m _ hσ hν hg' hg h1 ?_ ?_ (hf a) (hf 0) hm hc.le
    (frameLeviGenerators w n l) C hC τ D hcover F (fun φ k _ => hF φ k (mem_univ _)) ?_ hτ ?_
  · have hx : frameExtension Af ((1,0,0) : B × B × B) = (1,0,0) := by
      simp [frameExtension, ← Algebra.TensorProduct.one_def]
    rw [← hx]
    exact hs _ (by simp) _ (hx ▸ finiteFrameValue_first σ a)
  · have hx : frameExtension Af ((0,1,0) : B × B × B) = (0,1,0) := by
      simp [frameExtension, ← Algebra.TensorProduct.one_def]
    rw [← hx]
    exact hs _ (by simp) _ (hx ▸ finiteFrameValue_second σ a)
  · intro φ t ht' u
    rw [hd φ t ht', adelicFrameModulation_box]
  intro φ s hs' g
  rcases hs' with (hs' | ⟨u,rfl⟩) | ⟨t,rfl⟩
  · change s = w at hs'
    subst s
    obtain ⟨z,hz,hzw⟩ := hw φ g
    rw [hzw]
    have hz' (f : Z → ℂ) : ‖adelicFrameDiscrepancy σ a dx dw dy ν m (η.real univ) (z • f)‖ =
        ‖adelicFrameDiscrepancy σ a dx dw dy ν m (η.real univ) f‖ := by
      simp only [adelicFrameDiscrepancy, Pi.smul_apply, integral_smul, ← smul_sub, norm_smul, hz, one_mul]
    rw [hz']
    apply congrArg norm
    have hiso : ∀ᵐ y ∂η, MeasurePreserving (T y) μ μ ∧ ∀ x z, P (T y x) (T y z) = P x z := by
      obtain ⟨ψ,hψ⟩ := exists_frameBoxTest_one L
      filter_upwards [hi] with y hy
      have hp := splitFrameAction_pairing σ a (U y) (V y) hy.1 hy.2
      exact ⟨measurePreserving_splitFrameEquiv b σ a hu (U y) (V y) hp (frameBoxTest L ψ)
        (hψ.trans_ne one_ne_zero) (ht ψ).1 ⟨(ht ψ).1.measurable,L,inferInstance,ψ,fun _ => le_rfl⟩
        (ht ψ).2.1 (ht ψ).2.2, hp⟩
    have h0 : ∀ᵐ y ∂η, T y 0 = 0 := hadd.mono fun y hy => by simpa using hy 0 0
    refine adelicFrameDiscrepancy_fourier σ a dx dw dy ν m Γ η T μ P Q hT hiso h0 he hg'
      _ _ (hbox φ g) (hft φ g).2 ?_ ?_ (hE φ g) ?_
    · filter_upwards [hiso] with y hy
      exact hasSum_framePoisson_isometry b σ a hu (F φ g) (hFc φ g) (hbox φ g) (hft φ g).1
        (hft φ g).2 (T y) hy.1 hy.2 (U y) (V y).toHomeomorph (fun _ => rfl)
    · exact quadraticPhaseSeries_of_box b σ a hu (F φ g) (hFc φ g) (hbox φ g) (hft φ g).1 (hft φ g).2
    · have h := hE φ (w * g)
      have hzq (f : Z → ℂ) : phaseIntegralSeries μ Q (z • f) = z • phaseIntegralSeries μ Q f := by
        simp only [phaseIntegralSeries, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          tsum_mul_left, mul_add]
      rw [hzw, hzq, smul_comm (η.real univ) z] at h
      simp only [Pi.smul_apply, integral_smul] at h
      exact smul_right_injective ℂ (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)) h
  · obtain ⟨z,hz,hzn⟩ := hn φ u g
    rw [hzn, ← adelicFrameDiscrepancy_modulation σ a dx dw dy ν m (η.real univ) hν u (F φ g)]
    simp only [adelicFrameDiscrepancy, Pi.smul_apply, integral_smul, ← smul_sub, norm_smul, hz, one_mul]
  · unfold adelicFrameDiscrepancy
    rw [hE φ (l t * g), hE φ g, hlevi, phaseIntegralSeries_levi, ← he]
    exact congrArg (fun z => ‖z - η.real univ • phaseIntegralSeries μ Q (F φ g)‖)
      (integral_puncturedThetaMeasure_levi η T t⁻¹ hT (hcomm t⁻¹) (F φ g))

local notation "H" => adelicFrameUnitary σ a
local notation "j" => frameUnitaryDiagonal σ a
local notation "T" => adelicUnitaryAction σ a
open LeftCosetSpace

/-- In the division case, finite volumes and the two normalized rectangles
suffice for comparison of the isotropic and nonisotropic masses. -/
theorem IsNormalizedFrameFamily.distinguished_masses_division
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (h : IsNormalizedFrameFamily σ a e b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (ρ : Measure H) [ρ.IsHaarMeasure] {v : ℝ≥0∞}
    (hρ : HasFiniteDomainMass (j).range ρ v)
    (hf : ∀ t, t ≠ 0 → t ≠ a → HasFiniteFrameStabilizerVolume σ a t)
    {m₀ m₁ : ℝ}
    (h₀ : HasFrameOrbitRectangle σ a j ρ T 0 (adelicFrameFiber σ a dx dw dy ν 0) m₀)
    (h₁ : HasFrameOrbitRectangle σ a j ρ T a (adelicFrameFiber σ a dx dw dy ν a) m₁) :
    m₀ = v.toReal ∧ m₁ = v.toReal := by
  obtain ⟨m, hm₀, hm₁, hu⟩ := h.exists_unfolding σ a e b ha hσ hdiv ρ hρ hf h₀ h₁
  have hd := isDiscrete_frameUnitaryDiagonal σ a
  have : IsFiniteMeasure (ρ.restrict (frameUnitaryDomain σ a)) := by
    constructor
    rw [Measure.restrict_apply_univ,frameUnitaryDomain,hρ.mass _ hd ρ]
    exact lt_top_iff_ne_top.mpr hρ.1
  have hl : IsLinearFrameUnfolding σ a dx dw dy ν m (ρ.restrict (frameUnitaryDomain σ a))
      (realUnitaryAction σ a) (finiteUnitaryAction σ a) := ⟨hu,adelicUnitaryAction_levi σ a ha⟩
  let p := Module.finBasis ℚ B
  let L := Submodule.span ℤ (insert 1 (range p))
  have : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span ((finite_range p).insert 1),
    eq_top_iff.mpr (p.span_eq.ge.trans (Submodule.span_mono fun _ hx =>
      Submodule.subset_span (mem_insert_of_mem _ hx)))⟩
  have he := hl.masses_eq b σ a dx dw dy ν m _ _ _ e h hσ ha hdiv L
    (Submodule.subset_span (mem_insert _ _))
  rw [hm₀, hm₁, measureReal_def, Measure.restrict_apply_univ, frameUnitaryDomain, hρ.mass _ hd ρ] at he
  exact he.symm

end Langlands.Global.WeilSiegel
