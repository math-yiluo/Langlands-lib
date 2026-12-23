import Langlands.Global.HermitianPlanePlaces
import Langlands.Global.HermitianPlaneWeights
import Langlands.Global.HermitianSplitPatch
import Langlands.Global.SimilitudeDiagonalAdjoint

/-! # Matching finite plane levels away from their prime divisors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
open Set
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
open Langlands.Shimura.AlgebraInvolution RationalLattice
variable {θ : AlgebraInvolution ℚ D} {Λ : Subring D} {n : ℕ}
local notation "O" => finiteAdelicOrder Λ
local notation "τ" => θ.baseChange Af
local notation "p" => framePlaceProjector (planeLevelPlaces n)
local notation "inclD" => (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] F)

/-- On the complement of the level primes the two parameters agree after
congruence by a unit that is one modulo the level. -/
def HasPlaneLevelMatch (θ : AlgebraInvolution ℚ D) (Λ : Subring D) (n : ℕ) (b d : D) : Prop :=
  ∃ t : Fˣ, IsPlaneLevelUnit (finiteAdelicOrder Λ) n t ∧
    framePlaceProjector (planeLevelPlaces n) • (θ.baseChange Af (t:F) * inclD b * (t:F) - inclD d) =
      θ.baseChange Af (t:F) * inclD b * (t:F) - inclD d

private theorem patched_level_unit (hΛ : θ.IsStableOrder Λ) (hn : n ≠ 0) (x : F) (hx : x ∈ O) :
    framePatch p (algebraMap Af F 1) x - 1 ∈ adelicFrameOrder Λ n := by
  rw [_root_.map_one,framePatch_sub_one,sub_self,smul_zero,zero_add]
  exact complement_smul_planeLevel hΛ hn ((O).sub_mem hx (O).one_mem)

omit [Module.Finite ℚ D] in
private theorem patch_complement (w : Fˣ) :
    (1-p) • (framePatchUnit (framePlaceProjector_idem (planeLevelPlaces n)) (AlgEquiv.refl : F ≃ₐ[Af] F) 1 w : F) =
    (1-p) • w.val := by
  have h₁ : (1-p)*p = 0 := by rw [sub_mul,one_mul,framePlaceProjector_idem,sub_self]
  have h₂ : (1-p)*(1-p) = (1-p) := by rw [mul_sub,mul_one,h₁,sub_zero]
  change (1-p) • (p • _ + (1-p) • w.val) = _
  rw [smul_add,smul_smul,h₁,zero_smul,zero_add,smul_smul,h₂]

private theorem match_of_factor (hΛ : θ.IsStableOrder Λ) (hn : n ≠ 0)
    (b : Dˣ) (hb : θ (b:D) = b) (d : Dˣ) (w : Fˣ)
    (hw : IsIntegralFrameFactor (θ.hermitianTwist b hb) (↑(b⁻¹*d) : D) Λ (planeLevelPlaces n) w) :
    HasPlaneLevelMatch θ Λ n b d := by
  let t := framePatchUnit (framePlaceProjector_idem (planeLevelPlaces n)) (AlgEquiv.refl : F ≃ₐ[Af] F) 1 w
  have ht : (1-p) • t.val = (1-p) • w.val := patch_complement w
  have hτ : (1-p) • τ t.val = (1-p) • τ w.val := by rw [← (τ).apply_smul,ht,(τ).apply_smul]
  refine ⟨t,⟨patched_level_unit hΛ hn _ hw.integral,?_⟩,?_⟩
  · change framePatch p (algebraMap Af F (↑(1:Afˣ)⁻¹:Af)) (↑w⁻¹:F) - 1 ∈ _
    rw [inv_one,Units.val_one]
    exact patched_level_unit hΛ hn _ hw.integralInv
  have h : (1-p) • (τ t.val * inclD b.val * t.val) = (1-p) • inclD d.val := by
    rw [← smul_mul_assoc,← smul_mul_assoc,hτ,smul_mul_assoc,smul_mul_assoc,
      ← mul_smul_comm,ht,mul_smul_comm]
    change (1-p) • (τ w.val * ((1:Af) ⊗ₜ[ℚ] b.val) * w.val) = _
    rw [((IsFrameAdjoint.twist θ b hb).baseChange Af).adjoint w.val,mul_assoc,← mul_smul_comm,
      hw.factor,mul_smul_comm]
    change (1-p) • (inclD b.val * inclD (↑(b⁻¹*d):D)) = _
    rw [← _root_.map_mul,Units.val_mul,← mul_assoc,b.mul_inv,one_mul]
  exact (sub_eq_zero.mp (show (τ t.val * inclD b.val * t.val - inclD d.val) -
    p • (τ t.val * inclD b.val * t.val - inclD d.val) = 0 by
    have hz : (1-p) • (τ t.val * inclD b.val * t.val - inclD d.val) = 0 := by rw [smul_sub,h,sub_self]
    rwa [sub_smul,one_smul] at hz)).symm

/-- A single divisibility condition suffices for all scalar levels. -/
theorem exists_planeLevelMatch [IsSimpleRing D] (hθ : θ.IsSecondKind) (hΛ : θ.IsStableOrder Λ)
    (b d : Dˣ) (hb : θ (b:D) = b) (hd : θ (d:D) = d) :
    ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, N ≠ 0 → L ∣ N → 4 ∣ N ∧ HasPlaneLevelMatch θ Λ N b d := by
  have hi : θ (↑b⁻¹:D) = ↑b⁻¹ := by
    rw [← θ.units_val,θ.units_inv,show θ.units b = b from Units.ext hb]
  have hs : θ.hermitianTwist b hb (↑(b⁻¹*d):D) = ↑(b⁻¹*d) := by
    rw [hermitianTwist_apply,Units.val_mul,θ.apply_mul,hd,hi,mul_assoc,mul_assoc,b.inv_mul,mul_one]
  obtain ⟨S,hS⟩ := exists_integralFrameFactor _ (hθ.twist b hb) (b⁻¹*d) hs Λ hΛ.fg hΛ.span
  refine ⟨4 * framePlaceModulus S,mul_pos (by decide) (framePlaceModulus_pos S),fun N hn hN =>
    ⟨(dvd_mul_right _ _).trans hN,?_⟩⟩
  obtain ⟨w,hw⟩ := hS _ (subset_planeLevelPlaces hn ((dvd_mul_left _ _).trans hN))
  exact match_of_factor hΛ hn b hb d w hw

theorem compact_open_planeOrder (hΛ : θ.IsStableOrder Λ) : IsCompact (O : Set F) ∧ IsOpen (O : Set F) := by
  have he : (adelicFrameOrder Λ 1 : Set F) = (O : Set F) := by
    ext x
    simp only [SetLike.mem_coe,adelicFrameOrder,mem_frameScaledOrder,one_smul,exists_eq_right]
  rw [← he]
  exact adelicFrameOrder_compact_open hΛ one_ne_zero

theorem planeOrder_mem {x : D} (hx : x ∈ Λ) : inclD x ∈ O := by
  change inclD x ∈ finiteAdelicClosure (Λ : Set D)
  exact subset_closure ⟨_,hx,rfl⟩

variable [IsSimpleRing D] {r : ℕ} (θ) (c : ι → D)
    (l : Basis (Fin r) ℚ (rationalLevels θ))
local notation "C" => (fun j => (1 : Af) ⊗ₜ[ℚ] c j)
local notation "z" => (fun i => (1 : Af) ⊗ₜ[ℚ] planeParameter θ i)
variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}

variable [DecidableEq ι] {u : ι → FiniteAdeles ℚ ⊗[ℚ] D}
    {J : AddSubgroup (Option ι → Option ι → FiniteAdeles ℚ ⊗[ℚ] D)}

theorem IsNormalizedPlaneFamily.orbit_mass_eq_of_match (h : IsNormalizedPlaneFamily e θ c l dx dw dy ν)
    (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i)) (hΛ : θ.IsStableOrder Λ)
    (hn : n ≠ 0) (hn' : 4 ∣ n) (H : IsPlaneCongruenceLevel τ C u O n J)
    (i k : rationalLevels θ) (hb : planeParameter θ i ∈ Λ) (hd : planeParameter θ k ∈ Λ)
    (hm : HasPlaneLevelMatch θ Λ n (planeParameter θ i) (planeParameter θ k))
    (hO : MeasurableSet (H.orbit (z k))) : ν i (H.orbit (z i)) = ν k (H.orbit (z k)) := by
  obtain ⟨t,ht,he⟩ := hm
  obtain ⟨hk,ho⟩ := compact_open_planeOrder hΛ
  obtain ⟨hk',ho'⟩ := adelicFrameOrder_compact_open hΛ hn
  exact h.orbit_mass_eq e θ c l H hc (fun r => (hu r).map inclD) hk ho hk' ho'
    (planeLevel_pivot hΛ hn hn') (framePlaceProjector_idem _) (fun _ hx =>
      smul_mem_frameScaledOrder hx (integral_smul_mem_frameOrder hΛ (framePlaceProjector_integral _)))
    ht i k (planeOrder_mem hb) (planeOrder_mem hd) he hO

end Langlands.Global.WeilSiegel
