import Langlands.Global.HermitianFramePoisson
import Langlands.Global.HermitianGraphDecay
import Langlands.Global.PhaseOverlapDecay

/-! # Graph decay of Hermitian phase integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura
open scoped TensorProduct ComplexConjugate

namespace Langlands.Global.WeilSiegel

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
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

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable (U : AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] B))

/-- The three simultaneous finite constraints on displacements. -/
def frameDisplacements : AddSubgroup Xf := U.prod (U.prod U)

/-- Real part of the endomorphism in the polarization at a rational unit. -/
def realFrameRightLinear (t : Bˣ) : X →ₗ[ℝ] X where
  toFun := extendedFrameRight ℝ t
  map_add' := map_add _
  map_smul' c x := by simp [extendedFrameRight_apply, frameRight]

private theorem frame_graph_exclusion (t : symmetricFrequency σ) {H : ℝ}
    (ht : ¬ HasShortGraphVector σ U H t) (γ : Z) (hγ : γ ∈ frameLattice B)
    (hk : γ.2 ∈ frameDisplacements U)
    (hl : extendedFrameRight Af t.val γ.2 ∈ frameDisplacements U)
    (hx : ‖γ.1‖ ≤ H) (hy : ‖realFrameRightLinear t.val γ.1‖ ≤ H) : γ = 0 := by
  obtain ⟨x, rfl⟩ := hγ
  change extendedFrameRight Af t.val (frameExtension Af x) ∈ frameDisplacements U at hl
  change ‖extendedFrameRight ℝ t.val (frameExtension ℝ x)‖ ≤ H at hy
  rw [extendedFrameRight_extension] at hl hy
  change ‖frameExtension ℝ x‖ ≤ H at hx
  simp only [Prod.norm_def, max_le_iff] at hx hy
  have hz (u : B) (hu : (1 : Af) ⊗ₜ[ℚ] u ∈ U) (hv : (1 : Af) ⊗ₜ[ℚ] (u * (t.val : B)) ∈ U)
      (hu' : ‖(1 : ℝ) ⊗ₜ[ℚ] u‖ ≤ H) (hv' : ‖(1 : ℝ) ⊗ₜ[ℚ] (u * (t.val : B))‖ ≤ H) : u = 0 := by
    by_contra h
    have h' : u * (t.val : B) ≠ 0 := fun he => h (t.val.isUnit.mul_left_inj.mp
      (he.trans (zero_mul _).symm))
    exact ht ⟨u, ⟨h, hu', hu⟩, h', hv', hv⟩
  have he : x = 0 := Prod.ext (hz x.1 hk.1 hl.1 hx.1 hy.1) (Prod.ext
    (hz x.2.1 hk.2.1 hl.2.1 hx.2.1 hy.2.1) (hz x.2.2 hk.2.2 hl.2.2 hx.2.2 hy.2.2))
  rw [he, map_zero]

local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "Q" => adelicFramePhase σ a

/-- The inverse phase integrals indexed by symmetric units. -/
def framePhaseIntegral (f : Z → ℂ) (t : symmetricFrequency σ) : ℂ :=
  ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂frameHaar b

/-- A common bound for the unweighted integral and the rescaled off-box integrals. -/
def frameDecayConstant (δ C : ℝ) (f : Z → ℂ) : ℝ :=
  max (∫ x, ‖f x‖ ∂frameHaar b) (Real.sqrt (2 * C * (4 / δ) ^ finrank ℝ X))

private theorem rescale_decay {u r δ C : ℝ} {n d : ℕ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (hd : d = 6 * n) (h : u ^ 2 ≤ 2 * C * (4 / (δ * r ^ 3)) ^ d) :
    u * r ^ (9 * n) ≤ Real.sqrt (2 * C * (4 / δ) ^ d) := by
  have hr' : 0 < r := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← pow_mul, show 9 * n * 2 = 3 * d by omega, pow_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, show 4 / (δ * r ^ 3) * r ^ 3 = 4 / δ by field_simp]

variable [IsSimpleRing B]

/-- The polar graph volume bound has exponent `6*n` for the squared norm,
so at radius `δ*r^3` it gives the required exponent `9*n` for the norm. -/
theorem hasGraphDecay_framePhaseIntegral (hσ : σ.IsSecondKind) (hU : MeasurableSet (U : Set Bf))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (f : Z → ℂ)
    (hfm : Measurable f) (hf : Integrable f (frameHaar b))
    (hFm : Measurable (F f)) (hF : Integrable (F f) (frameHaar b))
    (hinv : ∀ x, (∫ y, F f y * conj (P x y : ℂ) ∂frameHaar b) = f x)
    (ho : HasOverlapBound (frameHaar b) (frameDisplacements U) (finrank ℝ X + 1) C f)
    (ho' : HasOverlapBound (frameHaar b) (frameDisplacements U) (finrank ℝ X + 1) C (F f)) :
    HasGraphDecay σ U δ (frameDecayConstant b δ C f) (framePhaseIntegral b σ a f) := by
  constructor
  · intro t
    apply le_max_of_le_left
    unfold framePhaseIntegral
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp
  intro r hr t ht
  apply le_max_of_le_right
  have hd : finrank ℝ X = 6 * finrank ℝ σ.realSkew := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_real_eq_twice_skew σ hσ]
    omega
  have hr' : 0 < r := by linarith
  have hv : Measurable (extendedFrameRight Af t.val) := by
    apply Continuous.measurable
    change Continuous (frameRight ((1 : Af) ⊗ₜ[ℚ] (t.val : B)))
    unfold frameRight
    fun_prop
  have hk : MeasurableSet (frameDisplacements U : Set Xf) := hU.prod (hU.prod hU)
  let : SecondCountableTopology Z := inferInstance
  let : BorelSpace Z := inferInstance
  apply rescale_decay hr hδ hd
  exact norm_quadratic_integral_sq_le_of_overlap (frameHaar b) (frameLattice B)
    (isAddFundamentalDomain_frameDomain b) (frameHaar_frameDomain b) P
    (adelicFramePairing_add_right σ a) (adelicFramePairing_add_left σ a)
    (continuous_subtype_val.comp (continuous_adelicFramePairing σ a)).measurable
    (Q t) (realFrameRightLinear t.val) (extendedFrameRight Af t.val).toAddMonoidHom hv
    (adelicFramePhase_add σ a t) (continuous_subtype_val.comp
      (continuous_adelicFramePhase σ a t)).measurable f hfm hf hFm hF hinv _ _ hk hk
    (by positivity) hC ho ho' (frame_graph_exclusion σ U t ht)

/-- Absolute summability of the phase coefficients under the two overlap
bounds and inversion, when the algebra is a division algebra. -/
theorem summable_framePhaseIntegral (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (hU : IsCompact (U : Set Bf)) {C : ℝ} (hC : 0 ≤ C) (f : Z → ℂ)
    (hfm : Measurable f) (hf : Integrable f (frameHaar b))
    (hFm : Measurable (F f)) (hF : Integrable (F f) (frameHaar b))
    (hinv : ∀ x, (∫ y, F f y * conj (P x y : ℂ) ∂frameHaar b) = f x)
    (ho : HasOverlapBound (frameHaar b) (frameDisplacements U) (finrank ℝ X + 1) C f)
    (ho' : HasOverlapBound (frameHaar b) (frameDisplacements U) (finrank ℝ X + 1) C (F f)) :
    Summable (framePhaseIntegral b σ a f) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_graph_gap U hU
  have hg := hasGraphDecay_framePhaseIntegral b σ a U hσ hU.measurableSet hδ hC f
    hfm hf hFm hF hinv ho ho'
  exact (summable_of_graph_decay σ U hσ hdiv hU hδ (le_max_of_le_right (Real.sqrt_nonneg _))
    hgap _ hg).1

end Langlands.Global.WeilSiegel
