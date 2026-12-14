import Langlands.Global.HermitianKernelIdentity
import Langlands.Global.HermitianOrbitComparison

/-! # Comparing orbital masses via a compact-test kernel limit -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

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

local notation "P" => adelicFramePairing σ a
local notation "Q" => adelicFramePhase σ a
local notation "μ" => frameHaar b
local notation "Γ" => frameLattice B
variable {Y G : Type*} [MeasurableSpace Y] [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ)

/-- Test functions on a group orbit with local box bounds and the prescribed
transformation laws for dilations, Fourier transformation and modulation. -/
def IsFrameTestOrbit (w : G) (n : Dual ℚ B → G) (C : Set G)
    (τ : ℝ → G) (D : ℝˣ → Dual ℝ A → G) (F : SchwartzMap X ℂ → G → Z → ℂ) : Prop :=
  (∀ φ, LocallyFrameBoxDominated (F φ) univ) ∧ (∀ φ g, Continuous (F φ g)) ∧
  (∀ φ, ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, F φ (D t u) =
    adelicFrameModulation σ a u 0 (adelicFrameDilation σ t (frameBoxTest L φ))) ∧
  (∀ φ r, 1 ≤ r → ∀ k ∈ C, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (τ r * k) = z • adelicFrameDilation σ r (F φ k)) ∧
  (∀ φ g, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (w * g) = z • phaseFourier μ P (F φ g)) ∧
  (∀ φ u g, ∃ z : ℂ, ‖z‖ = 1 ∧ F φ (n u * g) =
    z • adelicFrameModulation σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af) (F φ g))

/-- In the division algebra case the compact-test kernel limit supplies both
projected growth and the phase identity on the entire orbit. -/
theorem masses_eq_of_frameKernelLimit [IsSimpleRing B] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsHaarMeasure] [Submodule.IsLattice ℚ L] [∀ i, SFinite (ν i)]
    (hσ : σ.IsSecondKind) (hu : IsUnit (a : B)) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (hm : ∀ i, 0 ≤ m i) (c : ℝ) (hc : 0 < c)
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
    (horbit : IsFrameTestOrbit b σ a L w n C τ D F)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {r : ℕ} (e : Basis (Fin r) ℚ (rationalLevels σ))
    (hl : IsFrameKernelLimit b σ a e (adelicFrameMeasure σ a dx dw dy ν (fun _ => c))
      (η.real univ : ℂ)) : m a = c ∧ m 0 = c := by
  obtain ⟨hF, hFc, hd, hτ, hw, hn⟩ := horbit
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
  have ht : IsFrameFourierBox b σ a L := by
    intro φ
    have hd' := hd φ 1 (by simp) 0
    rw [adelicFrameModulation_box] at hd'
    have hf : frameAction σ a 1 0 φ = φ := by
      funext x
      simp [frameAction]
    rw [hf] at hd'
    rw [← hd']
    exact ⟨hFc φ _, hft φ _⟩
  refine masses_eq_of_hermitianOrbit b σ a dx dw dy L ν m hσ hu h1 hν ha hz hfa hfz hm c hc
    ?_ η U V hT hi he w n C hC τ D hcover F hF hFc hd hτ hw hn ?_
  · intro N hN
    rw [← map_restrict_adelicFrameMeasure]
    exact hl.hasTemperateGrowth b σ a e hu hσ hdiv L ht N
  · intro φ g
    rw [Complex.real_smul]
    exact hl.integral_eq_phase_of_box b σ a e hu hσ hdiv ht _ (hFc φ g) (hbox φ g)
      (hft φ g).1 (hft φ g).2

end Langlands.Global.WeilSiegel
