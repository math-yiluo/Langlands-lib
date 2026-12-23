import Langlands.Global.HermitianExtendedMeasure
import Langlands.Global.HermitianPlaneUnfolding
import Langlands.Global.HermitianPlaneNullParameters
import Langlands.Global.HermitianOrbitTube

/-! # A common section of the real orbit projections on the unit chart -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D)
section Scalar
variable (b : D) (S : Type) [CommRing S] [Algebra ℚ S]
local notation "G" => planeIsometriesOver θ c S
local notation "K" => extendedPlaneStabilizer θ c b S
local notation "v" => planeLevelVector (ι := ι) (θ.baseChange S) ((1:S) ⊗ₜ[ℚ] b)

/-- Inverse evaluation in one scalar extension. -/
def planeFactorProjection (g : G) : planeSpaceOver ι D S := g.val.symm v

theorem planeFactorProjection_fiber (g h : G) :
    planeFactorProjection θ c b S g = planeFactorProjection θ c b S h ↔ g * h⁻¹ ∈ K := by
  rw [planeFactorProjection,planeFactorProjection,LinearEquiv.symm_apply_eq,eq_comm]
  rfl

theorem planeFactorProjection_invariant (k g : G) (hk : k ∈ K) :
    planeFactorProjection θ c b S (k * g) = planeFactorProjection θ c b S g := by
  rw [planeFactorProjection_fiber,mul_inv_cancel_right]
  exact hk

theorem planeFactorProjection_value (i : rationalLevels θ) (hb : b = planeParameter θ i) (g : G) :
    planeValueOver θ c S (planeFactorProjection θ c b S g) = (1:S) ⊗ₜ[ℚ] (i:D) := by
  refine ((g⁻¹ : G).property v v).trans ?_
  change planeValueOver θ c S v = _
  rw [← extendedFrameTensor_planeLevelVector,planeValueOver_diagonal,hb]
  congr 1
  convert planeParameter_level θ i using 1
  simp [extendedFramePair,planeLevelVector,diagonalPair,map_neg,add_comm,neg_add_rev]
end Scalar

theorem planeProjection_prod [Module.Finite ℚ D] (b : D) : planeProjection θ c b =
    Prod.map (planeFactorProjection θ c b ℝ) (planeFactorProjection θ c b (FiniteAdeles ℚ)) := by
  funext g
  change (g.1.val.symm (extendedFrameTensor (k := ℚ) (1:ℝ) (planeLevelVector θ b)),
    g.2.val.symm (extendedFrameTensor (k := ℚ) (1:FiniteAdeles ℚ) (planeLevelVector θ b))) = _
  rw [extendedFrameTensor_planeLevelVector,extendedFrameTensor_planeLevelVector]
  rfl

variable [Module.Finite ℚ D] (hc : ∀ i, θ (c i) = c i)
local notation "A" => ℝ ⊗[ℚ] D
local notation "X" => planeSpaceOver ι D ℝ
local notation "G" => planeIsometriesOver θ c ℝ
local notation "σ" => θ.baseChange ℝ
local notation "d" => (fun j => (1:ℝ) ⊗ₜ[ℚ] c j)
local notation "P" => ((ι → A) × θ.realSkew × Aˣ)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

/-- The shear parameter at the prescribed skew coordinate. -/
def realShearEntry (p : P) : A := (p.2.1 : A) - (2:ℝ)⁻¹ • realPlaneBlock θ c p.1

omit [Module.Finite ℚ D] in
include hc in
private theorem realShearEntry_trace (p : P) :
    realPlaneBlock θ c p.1 + (realShearEntry θ c p + (σ) (realShearEntry θ c p)) = 0 := by
  have hw : (σ) (p.2.1 : A) = -(p.2.1 : A) := p.2.1.property
  rw [realShearEntry,map_sub,hw,AlgebraInvolution.apply_smul,realPlaneBlock_symmetric θ c hc]
  have h (x : A) : (2:ℝ)⁻¹ • x + (2:ℝ)⁻¹ • x = x := by
    rw [← add_smul,show (2:ℝ)⁻¹ + (2:ℝ)⁻¹ = 1 by norm_num,one_smul]
  conv_lhs => lhs; rw [← h (realPlaneBlock θ c p.1)]
  abel

/-- The same inverse shear and scale serve for all levels. -/
def realPlaneSection (hc : ∀ i, θ (c i) = c i) (p : P) : G :=
  (planeScale (σ) d p.2.2 * planeShear (σ) d (by intro j; rw [AlgebraInvolution.baseChange_tmul,hc])
    p.1 (realShearEntry θ c p) (realShearEntry_trace θ c hc p))⁻¹

omit [Module.Finite ℚ D] in
theorem realPlaneSection_apply (p : P) (x : X) :
    (realPlaneSection θ c hc p).val x =
      (x.1 - fun j => p.1 j * (↑p.2.2⁻¹ * x.2.1), ↑p.2.2⁻¹ * x.2.1,
       (σ) p.2.2 * x.2.2 - realShearEntry θ c p * (↑p.2.2⁻¹ * x.2.1) +
         diagonalPair (σ) d p.1 (x.1 - fun j => p.1 j * (↑p.2.2⁻¹ * x.2.1))) := rfl

theorem continuous_realPlaneSection : Continuous (realPlaneSection θ c hc) := by
  have hP : Continuous (Function.uncurry (diagonalPair (σ) d)) :=
    IsModuleTopology.continuous_bilinear_of_finite_left (diagonalBilinear (σ) d)
  have hi : Continuous (σ) := (σ).linear.continuous_of_finiteDimensional
  have hr : Continuous (realShearEntry θ c) := continuous_snd.fst.subtype_val.sub
    (((realPlaneBlock_smooth θ c).continuous.comp continuous_fst).const_smul ((2:ℝ)⁻¹))
  apply continuous_pairingIsometry_family ℝ (extendedFramePair (σ) d)
  · intro x
    simp only [realPlaneSection_apply]
    have : Continuous fun p : P => diagonalPair (σ) d p.1
        (x.1 - fun j => p.1 j * (↑p.2.2⁻¹ * x.2.1)) := hP.comp (continuous_fst.prodMk (by fun_prop))
    fun_prop
  · intro x
    change Continuous fun p : P =>
      (x.1 + fun j => p.1 j * x.2.1,(p.2.2:A) * x.2.1,
        (σ) (↑p.2.2⁻¹:A) * (x.2.2 - diagonalPair (σ) d p.1 x.1 + realShearEntry θ c p * x.2.1))
    have : Continuous fun p : P => diagonalPair (σ) d p.1 x.1 :=
      hP.comp (continuous_fst.prodMk continuous_const)
    fun_prop

variable (i : rationalLevels θ) (b : D) (hb : b = planeParameter θ i)
local notation "π₀" => planeFactorProjection θ c b ℝ
local notation "W" => realPlaneSection θ c hc
local notation "K" => extendedPlaneStabilizer θ c b ℝ

omit [Module.Finite ℚ D] in
include hb in
theorem planeFactorProjection_section : (π₀) ∘ (W) = realPlaneChart θ c i := by
  have hs : θ b = b := by
    have hi : θ (i:D) = (i:D) := sub_eq_zero.mp i.property
    rw [hb,planeParameter,θ.apply_smul,map_neg,hi]
  have he : -(b+b) = (i:D) := by
    conv_lhs => arg 1; rhs; rw [← hs]
    rw [hb,planeParameter_level]
  have hl : -(σ) ((1:ℝ) ⊗ₜ[ℚ] b) = (2:ℝ)⁻¹ • realLevel θ i := by
    rw [AlgebraInvolution.baseChange_tmul,hs,realLevel,← he,TensorProduct.tmul_neg,
      TensorProduct.tmul_add,smul_neg,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]
  funext p
  change ((0:ι → A) + fun j => p.1 j * 1,(p.2.2:A) * 1,
    (σ) (↑p.2.2⁻¹:A) * (-(σ) ((1:ℝ) ⊗ₜ[ℚ] b) - diagonalPair (σ) d p.1 0 +
      realShearEntry θ c p * 1)) = _
  simp only [hl,realPlaneChart,AlgebraInvolution.hyperbolicLast,← AlgebraInvolution.units_inv,
    AlgebraInvolution.units_val,diagonalPair,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
    sub_zero,mul_one,zero_add,smul_sub,realShearEntry]
  congr 2
  abel_nf

include hc in
theorem isEmbedding_realPlaneChart : IsEmbedding (realPlaneChart θ c i) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let f : X → (ι → A) × A × A := fun x => (x.1, (σ).hyperbolicSkew x.2.1 x.2.2, x.2.1)
  have hf : Continuous f := by
    have hi : Continuous (σ) := (σ).linear.continuous_of_finiteDimensional
    unfold f AlgebraInvolution.hyperbolicSkew
    fun_prop
  apply IsEmbedding.of_comp (continuous_realPlaneChart θ c i) hf
  have he : f ∘ realPlaneChart θ c i = Prod.map id (Prod.map (Subtype.val : θ.realSkew → A)
      (Units.val : Aˣ → A)) := by
    funext p
    exact Prod.ext rfl (Prod.ext ((σ).hyperbolicValue_skew_last (realPlaneBlock θ c)
      (realLevel θ i) (realLevel_symmetric θ i) p.1 (realPlaneBlock_symmetric θ c hc p.1)
      p.2.2 p.2.1 p.2.1.property).2 rfl)
  rw [he]
  exact IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.prodMap Units.isOpenEmbedding_val.isEmbedding)

omit [Module.Finite ℚ D] in
theorem mem_realPlaneChart_range (x : X) (hv : planeValueOver θ c ℝ x = realLevel θ i)
    (hu : IsUnit x.2.1) : x ∈ range (realPlaneChart θ c i) := by
  refine ⟨(x.1,⟨(σ).hyperbolicSkew x.2.1 x.2.2,(σ).apply_hyperbolicSkew _ _⟩,hu.unit),?_⟩
  rw [realPlaneChart,← hv]
  exact Prod.ext rfl (Prod.ext rfl ((σ).hyperbolicLast_value_skew (realPlaneBlock θ c) x.1 hu.unit x.2.2))

include hb in
theorem map_nhds_realPlaneSection (p : P) :
    map (π₀) (𝓝 (W p)) ≤ map ((π₀) ∘ (W)) (𝓝 p) := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hπ : Continuous (π₀) := (continuous_pairingIsometry_eval ℝ _
    (planeLevelVector (ι := ι) (σ) ((1:ℝ) ⊗ₜ[ℚ] b))).comp continuous_inv
  have he := planeFactorProjection_section θ c hc i b hb
  rw [he,(isEmbedding_realPlaneChart θ c hc i).map_nhds_eq,← he]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hπ.continuousAt,?_⟩
  have hu : IsUnit ((π₀) (W p)).2.1 := by
    change IsUnit (((π₀) ∘ (W)) p).2.1
    rw [he]
    exact p.2.2.isUnit
  filter_upwards [(hπ.snd.fst.continuousAt).preimage_mem_nhds (Units.isOpenEmbedding_val.isOpen_range.mem_nhds hu)] with g hg
  rw [he]
  exact mem_realPlaneChart_range θ c i _ (planeFactorProjection_value θ c b ℝ i hb g) hg

variable {E : Type} [NormedAddCommGroup E] (k : E → planeIsometriesOver θ c ℝ)

include hb in
theorem map_nhds_realPlaneTube (hk : map k (𝓝 0) = 𝓝[(K : Set G)] 1) (hk₀ : k 0 = 1) (p : P) :
    map (orbitTubeMap k (W)) (𝓝 (0,p)) = 𝓝 (W p) := by
  let : Zero P := ⟨p⟩
  exact map_nhds_orbitProduct (p := π₀) (f := W)
    (fun g h => (planeFactorProjection_fiber θ c b ℝ g h).mp)
    (continuous_realPlaneSection θ c hc).continuousAt (map_nhds_realPlaneSection θ c hc i b hb p) hk hk₀

include hb in
theorem isOrbitTube_realPlane (hk : Continuous k) (hmem : ∀ z, k z ∈ K)
    (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ) :
    IsOrbitTube (K).subtype (π₀) k (W) (realPlaneMeasure θ c dx dw dy i) (dx.prod (dw.prod dy)) := by
  refine ⟨hk,continuous_realPlaneSection θ c hc,
    fun z y => planeFactorProjection_invariant θ c b ℝ _ y z.property,
    fun z y => planeFactorProjection_invariant θ c b ℝ _ y (hmem z),?_,?_,?_⟩
  · rw [planeFactorProjection_section θ c hc i b hb]; exact continuous_realPlaneChart θ c i
  · rw [planeFactorProjection_section θ c hc i b hb]; exact (isEmbedding_realPlaneChart θ c hc i).injective
  · rw [planeFactorProjection_section θ c hc i b hb]; rfl

end Langlands.Global.WeilSiegel
