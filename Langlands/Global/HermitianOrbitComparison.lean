import Langlands.Global.HermitianFrameIsometry
import Langlands.Global.HermitianThetaReduction

/-! # The Hermitian mass comparison for an orbit of test functions -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

private theorem polar_of_preserves_value {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    (τ : AlgebraInvolution R D) (d : D) (U : D × D × D → D × D × D)
    (hU : ∀ x y, U (x + y) = U x + U y)
    (hQ : ∀ x, framePair τ d (U x) (U x) = framePair τ d x x) (x y : D × D × D) :
    frameTracePolar τ d (U x) (U y) = frameTracePolar τ d x y := by
  have h := hQ (x + y)
  rw [hU, framePair_add_left, framePair_add_right, framePair_add_right, hQ, hQ,
      framePair_add_left, framePair_add_right, framePair_add_right] at h
  unfold frameTracePolar
  congr 1
  linear_combination (norm := abel) h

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

/-- The measured action of a pair of real and finite automorphisms. -/
def splitFrameAction (U : X ≃L[ℝ] X) (V : Xf ≃ₜ+ Xf) : Z ≃ᵐ Z :=
  (splitFrameEquiv U V).toHomeomorph.toMeasurableEquiv

local notation "P" => adelicFramePairing σ a
local notation "Q" => adelicFramePhase σ a
local notation "μ" => frameHaar b
local notation "Γ" => frameLattice B

theorem splitFrameAction_pairing (U : X ≃L[ℝ] X) (V : Xf ≃ₜ+ Xf)
    (hU : ∀ x, realFrameValue σ a (U x) = realFrameValue σ a x)
    (hV : ∀ x, finiteFrameValue σ a (V x) = finiteFrameValue σ a x) (x y : Z) :
    P (splitFrameAction U V x) (splitFrameAction U V y) = P x y :=
  congrArg₂ splitCharacter
    (polar_of_preserves_value (σ.baseChange ℝ) (realLevel σ a) U (map_add U) hU x.1 y.1)
    (polar_of_preserves_value (σ.baseChange Af) (finiteLevel σ a) V (map_add V) hV x.2 y.2)

variable {Y G : Type*} [MeasurableSpace Y] [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)

/-- With the explicit rational lattice and trace Fourier transform, the
comparison requires only the orbit laws, reduction and geometric measure data. -/
theorem masses_eq_of_hermitianOrbit [IsSimpleRing B] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] [Submodule.IsLattice ℚ L] [∀ i, SFinite (ν i)]
    (hσ : σ.IsSecondKind) (hu : IsUnit (a : B)) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (hm : ∀ i, 0 ≤ m i) (c : ℝ) (hc : 0 < c)
    (hg : ∀ N : Submodule ℤ B, Submodule.IsLattice ℚ N →
      (frameMeasureSum σ a dx dw dy N ν (fun _ => c)).HasTemperateGrowth)
    (η : Measure Y) [IsFiniteMeasure η] (U : Y → X ≃L[ℝ] X) (V : Y → Xf ≃ₜ+ Xf)
    (hT : ∀ γ : Γ, Measurable fun y => splitFrameAction (U y) (V y) γ)
    (hi : ∀ᵐ y ∂η, (∀ x, realFrameValue σ a (U y x) = realFrameValue σ a x) ∧
      ∀ x, finiteFrameValue σ a (V y x) = finiteFrameValue σ a x)
    (he : puncturedThetaMeasure Γ η (fun y => splitFrameAction (U y) (V y)) =
      adelicFrameMeasure σ a dx dw dy ν m)
    (w : G) (n : Dual ℚ B → G) (C : Set G) (hC : IsCompact C)
    (τ : ℝ → G) (D : ℝˣ → Dual ℝ A → G)
    (hcover : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure (frameGenerators w n),
      ∃ r : ℝ, 1 ≤ r ∧ ∃ k ∈ C, D t u = γ * (τ r * k))
    (F : SchwartzMap X ℂ → G → Z → ℂ)
    (hF : ∀ φ, LocallyFrameBoxDominated (F φ) univ) (hFc : ∀ φ g, Continuous (F φ g))
    (hd : ∀ φ, ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, F φ (D t u) =
      adelicFrameModulation σ a u 0 (adelicFrameDilation σ t (frameBoxTest L φ)))
    (hτ : ∀ φ r, 1 ≤ r → ∀ k ∈ C, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (τ r * k) = z • adelicFrameDilation σ r (F φ k))
    (hw : ∀ φ g, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (w * g) = z • phaseFourier μ P (F φ g))
    (hn : ∀ φ u g, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (n u * g) =
      z • adelicFrameModulation σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af) (F φ g))
    (hE : ∀ φ g, (∫ x, F φ g x ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => c)) =
      η.real univ • phaseIntegralSeries μ Q (F φ g)) : m a = c ∧ m 0 = c := by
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
  have hiso : ∀ᵐ y ∂η, MeasurePreserving (T y) μ μ ∧ ∀ x z, P (T y x) (T y z) = P x z := by
    obtain ⟨φ, hφ⟩ := exists_frameBoxTest_one L
    let g := D 1 0
    have h0 : F φ g 0 ≠ 0 := by
      have hd' := hd φ 1 (by simp) 0
      rw [adelicFrameModulation_box] at hd'
      have hf : frameAction σ a 1 0 φ = φ := by
        funext x
        simp [frameAction]
      rw [hf] at hd'
      rw [show F φ g = _ from hd', hφ]
      exact one_ne_zero
    filter_upwards [hi] with y hy
    have hp := splitFrameAction_pairing σ a (U y) (V y) hy.1 hy.2
    exact ⟨measurePreserving_splitFrameEquiv b σ a hu (U y) (V y) hp (F φ g) h0
      (hFc φ g) (hbox φ g) (hft φ g).1 (hft φ g).2, hp⟩
  refine masses_eq_of_thetaReduction σ a dx dw dy L ν m hσ h1 hν ha hz hfa hfz hm c hc hg
    Γ η T μ P Q hT hiso ?_ he w n C hC τ D hcover F hF hFm hd hτ hw hn ?_ ?_ hE
  · exact Filter.Eventually.of_forall fun y γ δ => map_sub (splitFrameEquiv (U y) (V y)) _ _
  · intro φ g
    filter_upwards [hiso] with y hy
    exact hasSum_framePoisson_isometry b σ a hu (F φ g) (hFc φ g) (hbox φ g) (hft φ g).1
      (hft φ g).2 (T y) hy.1 hy.2 (U y) (V y).toHomeomorph (fun _ => rfl)
  · intro φ g
    exact quadraticPhaseSeries_of_box b σ a hu (F φ g) (hFc φ g) (hbox φ g) (hft φ g).1 (hft φ g).2

end Langlands.Global.WeilSiegel
