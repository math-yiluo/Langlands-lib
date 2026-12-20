import Langlands.Global.HermitianPlanePhase
import Langlands.Global.HermitianGraphDecay
import Langlands.Global.PhaseOverlapDecay

/-! # Decay of Hermitian phase integrals in the presence of a hyperbolic plane -/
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
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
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
open Langlands.Automorphic.CuspidalWhittaker
open scoped ComplexConjugate
variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (U : AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] D))

/-- Finite adelic displacements with every coordinate in a fixed subgroup. -/
def planeDisplacements (ι : Type) : AddSubgroup (planeSpaceOver ι D Af) where
  carrier := {x | (∀ i, x.1 i ∈ U) ∧ x.2.1 ∈ U ∧ x.2.2 ∈ U}
  zero_mem' := ⟨fun _ => U.zero_mem,U.zero_mem,U.zero_mem⟩
  add_mem' hx hy := ⟨fun i => U.add_mem (hx.1 i) (hy.1 i),
    U.add_mem hx.2.1 hy.2.1,U.add_mem hx.2.2 hy.2.2⟩
  neg_mem' hx := ⟨fun i => U.neg_mem (hx.1 i),U.neg_mem hx.2.1,U.neg_mem hx.2.2⟩

local notation "K" => planeDisplacements U ι

omit [Fintype ι] [Module.Finite ℚ D] in
theorem isClosed_planeDisplacements (hU : IsClosed (U : Set F)) : IsClosed (K : Set Xf) := by
  change IsClosed ({x : Xf | ∀ i, x.1 i ∈ U} ∩ ({x : Xf | x.2.1 ∈ U} ∩
    {x : Xf | x.2.2 ∈ U}))
  rw [ofPred_forall]
  exact (isClosed_iInter fun i => hU.preimage ((continuous_apply i).comp continuous_fst)).inter
    ((hU.preimage continuous_snd.fst).inter (hU.preimage continuous_snd.snd))

/-- Real linear map in the polarization at a unit frequency. -/
def realPlaneRightLinear (t : Dˣ) : X →ₗ[ℝ] X where
  toFun := extendedPlaneRight ℝ t
  map_add' := map_add _
  map_smul' r x := by
    change planeRight ((1 : ℝ) ⊗ₜ[ℚ] t.val) (r • x) = r • planeRight ((1 : ℝ) ⊗ₜ[ℚ] t.val) x
    ext <;> simp [planeRight]

private theorem plane_graph_exclusion (t : symmetricFrequency θ) {H : ℝ}
    (ht : ¬ HasShortGraphVector θ U H t) (γ : Z) (hγ : γ ∈ planeVectorLattice ι D)
    (hk : γ.2 ∈ K) (hl : extendedPlaneRight Af t.val γ.2 ∈ K)
    (hx : ‖γ.1‖ ≤ H) (hy : ‖realPlaneRightLinear t.val γ.1‖ ≤ H) : γ = 0 := by
  obtain ⟨x,rfl⟩ := hγ
  change extendedPlaneRight Af t.val (extendedFrameTensor (k := ℚ) (1:Af) x) ∈ K at hl
  change ‖extendedPlaneRight ℝ t.val (extendedFrameTensor (k := ℚ) (1:ℝ) x)‖ ≤ H at hy
  rw [extendedPlaneRight_diagonal] at hl hy
  change ‖extendedFrameTensor (k := ℚ) (1:ℝ) x‖ ≤ H at hx
  simp only [Prod.norm_def,max_le_iff] at hx hy
  have hz (u : D) (hu : (1 : Af) ⊗ₜ[ℚ] u ∈ U) (hv : (1 : Af) ⊗ₜ[ℚ] (u * (t.val : D)) ∈ U)
      (hu' : ‖(1 : ℝ) ⊗ₜ[ℚ] u‖ ≤ H) (hv' : ‖(1 : ℝ) ⊗ₜ[ℚ] (u * (t.val : D))‖ ≤ H) : u = 0 := by
    by_contra h
    have h' : u * (t.val : D) ≠ 0 := fun he => h (t.val.isUnit.mul_left_inj.mp
      (he.trans (zero_mul _).symm))
    exact ht ⟨u,⟨h,hu',hu⟩,h',hv',hv⟩
  have he : x = 0 := Prod.ext (funext fun i => hz (x.1 i) (hk.1 i) (hl.1 i)
    ((norm_le_pi_norm _ i).trans hx.1) ((norm_le_pi_norm _ i).trans hy.1)) (Prod.ext
      (hz x.2.1 hk.2.1 hl.2.1 hx.2.1 hy.2.1) (hz x.2.2 hk.2.2 hl.2.2 hx.2.2 hy.2.2))
  rw [he,map_zero]

local notation "P" => adelicPlanePairing θ c
local notation "μ₀" => planeHaar e
local notation "T" => phaseFourier μ₀ P
local notation "Q" => adelicPlanePhase θ c

/-- Coefficient of a symmetric unit in the phase series. -/
def planePhaseIntegral (f : Z → ℂ) (t : symmetricFrequency θ) : ℂ :=
  ∫ x, f x * (((Q t x)⁻¹ : Circle) : ℂ) ∂planeHaar e

/-- A bound uniform in the frequency, enlarged to cover the decay estimate. -/
def planeDecayConstant (δ C : ℝ) (f : Z → ℂ) : ℝ :=
  max (∫ x, ‖f x‖ ∂planeHaar e) (Real.sqrt (2 * C * (4 / δ) ^ finrank ℝ X))

private theorem rescale_plane_decay {u r δ C : ℝ} {n m : ℕ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (hd : 6 * n ≤ m) (h : u ^ 2 ≤ 2 * C * (4 / (δ * r ^ 3)) ^ m) :
    u * r ^ (9 * n) ≤ Real.sqrt (2 * C * (4 / δ) ^ m) := by
  have hr' : 0 < r := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (show 9 * n * 2 ≤ 3 * m by omega))
    (sq_nonneg u)).trans ?_
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [mul_assoc,← mul_pow,show 4 / (δ * r ^ 3) * r ^ 3 = 4 / δ by field_simp]

variable [IsSimpleRing D] [Nonempty ι]

theorem finrank_plane_ge_six_skew (hθ : θ.IsSecondKind) :
    6 * finrank ℝ θ.realSkew ≤ finrank ℝ X := by
  have h : finrank ℝ A ≤ finrank ℝ (ι → A) :=
    (LinearMap.pi fun _ : ι => LinearMap.id (R := ℝ) (M := A)).finrank_le_finrank_of_injective
      (fun _ _ he => congrFun he (Classical.arbitrary ι))
  rw [Module.finrank_prod,Module.finrank_prod]
  have := finrank_real_eq_twice_skew θ hθ
  omega

/-- One diagonal coordinate and the plane suffice for the graph decay exponent. -/
theorem hasGraphDecay_planePhaseIntegral (hθ : θ.IsSecondKind) (hU : IsCompact (U : Set F))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (f : Z → ℂ)
    (hfm : Measurable f) (hf : Integrable f μ₀) (hFm : Measurable (T f)) (hF : Integrable (T f) μ₀)
    (hinv : ∀ x, (∫ y, T f y * conj (P x y : ℂ) ∂planeHaar e) = f x)
    (ho : HasOverlapBound μ₀ K (finrank ℝ X + 1) C f)
    (ho' : HasOverlapBound μ₀ K (finrank ℝ X + 1) C (T f)) :
    HasGraphDecay θ U δ (planeDecayConstant e δ C f) (planePhaseIntegral e θ c f) := by
  constructor
  · intro t
    apply le_max_of_le_left
    unfold planePhaseIntegral
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp
  intro r hr t ht
  apply le_max_of_le_right
  have hr' : 0 < r := by linarith
  have hv : Measurable (extendedPlaneRight (ι := ι) Af t.val) := by
    apply Continuous.measurable
    change Continuous (planeRight (ι := ι) ((1 : Af) ⊗ₜ[ℚ] (t.val : D)))
    unfold planeRight
    fun_prop
  have hk : MeasurableSet (K : Set Xf) := (isClosed_planeDisplacements U hU.isClosed).measurableSet
  let : SecondCountableTopology Z := inferInstance
  let : BorelSpace Z := inferInstance
  apply rescale_plane_decay hr hδ (finrank_plane_ge_six_skew (ι := ι) θ hθ)
  exact norm_quadratic_integral_sq_le_of_overlap μ₀ (planeVectorLattice ι D)
    (isAddFundamentalDomain_planeDomain e) (planeHaar_planeDomain e) P
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (continuous_subtype_val.comp (continuous_adelicPlanePairing θ c)).measurable
    (Q t) (realPlaneRightLinear t.val) (extendedPlaneRight Af t.val).toAddMonoidHom hv
    (adelicPlanePhase_add θ c t) (continuous_subtype_val.comp
      (continuous_adelicPlanePhase θ c t)).measurable f hfm hf hFm hF hinv _ _ hk hk
    (by positivity) hC ho ho' (plane_graph_exclusion θ U t ht)

/-- Overlap bounds for a row test and its Fourier transform imply absolute
summability over the symmetric frequencies in a division algebra. -/
theorem summable_planePhaseIntegral_of_overlap (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hdiv : ∀ u : D, u ≠ 0 → IsUnit u) (hU : IsCompact (U : Set F))
    {C : ℝ} (hC : 0 ≤ C) (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d)
    (ho : HasOverlapBound μ₀ K (finrank ℝ X + 1) C f)
    (ho' : HasOverlapBound μ₀ K (finrank ℝ X + 1) C (T f)) :
    Summable (planePhaseIntegral e θ c f) := by
  obtain ⟨δ,hδ,hgap⟩ := exists_graph_gap U hU
  have hi := isPlaneRowTest_of_schwartzBruhat e f hf
  have hf' := planeFourier_isPlaneRowTest e θ c hc hu f hf
  have hg := hasGraphDecay_planePhaseIntegral e θ c U hθ hU hδ hC f hi.1.measurable hi.2.1
    hf'.1.measurable (planeFourier_properties e θ c hc hu f hf).1
    (planeFourier_inversion_of_schwartzBruhat e θ c hc hu f hf) ho ho'
  exact (summable_of_graph_decay θ U hθ hdiv hU hδ (le_max_of_le_right (Real.sqrt_nonneg _))
    hgap _ hg).1

end Langlands.Global.WeilSiegel
