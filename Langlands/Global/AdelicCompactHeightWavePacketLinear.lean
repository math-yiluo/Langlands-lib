import Langlands.Global.AdelicCompactHeightWavePacketRescale
import Langlands.Global.AdelicNormOneCuspidalPairing

/-! # The linear map from compact height profiles to norm-one packets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Analysis Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "H" => (Fin 1 → ℝ)
local notation "A" => AdelicGroupPoints F G
local notation "Q" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "S" => smoothHeightProfiles

/-- The compact height coefficient in one variable is evaluation of a
linear functional at the shifted frequency. -/
theorem compactHeightSpectralCoefficient_one (f : S) (σ t : H) :
    compactHeightSpectralCoefficient f.val σ t =
      heightProfileEval ((σ 0 : ℂ) + ((2 * Real.pi * t 0 : ℝ) : ℂ) * Complex.I) f := by
  rw [compactHeightSpectralCoefficient, heightProfileEval_eq]
  congr 1
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

variable (φ : AdelicGroupPoints F G → ℂ) (e : (Fin 1 → ℝ) →ₗ[ℝ] RealCharacterParameter F P) (σ : Fin 1 → ℝ)
local notation "s₀" => realToComplexParameter P (e σ)
local notation "e₀" => ((2 * Real.pi) • e)
local notation "U" => IsIwasawaCompact.compactHeightWavePacket hK φ e σ

/-- A compact-set majorant for the real shift of the defining series. -/
def IsIwasawaCompact.HasCompactHeightMajorant : Prop :=
  ∀ C : Set A, IsCompact C → ∃ u : ParabolicRationalCosets F p → ℝ, Summable u ∧
    ∀ a g, g ∈ C → ‖hK.eisensteinTerm φ s₀ g a‖ ≤ u a

variable (hφ : Continuous φ) (hm : hK.HasCompactHeightMajorant φ e σ)
private theorem continuous_slice {Y : Type*} [TopologicalSpace Y] {k : H × Y → ℂ}
    (h : Continuous k) (y : Y) : Continuous (fun t => k (t, y)) :=
  h.comp (continuous_id.prodMk continuous_const)

include hφ hm in
private theorem packetLine_continuous (g : A) :
    Continuous (fun t : H => hK.eisensteinSeries φ
      (s₀ + imaginaryParameter F P (e₀ t)) g) := by
  have h := hK.continuous_eisensteinSeries_alongShift φ hφ s₀ e₀ hm
  exact continuous_slice h g

omit [IsAffine G.X.left] [IsAffine P.X.left] [LocallyOfFiniteType G.X.hom] [IsClosedImmersion p.hom.hom.left] in
include hm in
private theorem packetLine_bound (g : A) :
    ∃ c : ℝ, ∀ t : H, ‖hK.eisensteinSeries φ (s₀ + imaginaryParameter F P (e₀ t)) g‖ ≤ c := by
  obtain ⟨u, hu, hb⟩ := hm {g} isCompact_singleton
  have hb₀ : ∀ a, ‖hK.eisensteinTerm φ s₀ g a‖ ≤ u a := fun a => hb a g (Set.mem_singleton g)
  exact ⟨∑' a, u a, fun t => hK.norm_eisensteinSeries_alongShift_le φ s₀ (e₀ t) g hu hb₀⟩

private theorem integrable_times_bounded {f g : H → ℂ} (hf : Integrable f) (hg : Continuous g)
    (hb : ∃ c : ℝ, ∀ t, ‖g t‖ ≤ c) : Integrable (fun t => f t * g t) := by
  obtain ⟨c, hc⟩ := hb
  exact hf.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hc)

include hφ hm in
theorem IsIwasawaCompact.integrable_compactHeightPacket_at (f : S) (g : A) :
    Integrable fun t : H => compactHeightSpectralCoefficient f.val σ t *
      hK.eisensteinSeries φ (s₀ + imaginaryParameter F P (e₀ t)) g := by
  have hI := (hK.mellinWeightedSection_compactHeight φ e σ f.property.1 f.property.2).1
  exact integrable_times_bounded hI (packetLine_continuous hK φ e σ hφ hm g)
    (packetLine_bound hK φ e σ hm g)

/-- The pointwise packet as a linear map of smooth compact profiles. -/
def IsIwasawaCompact.compactHeightPacketLinear
    (hφ₀ : Continuous φ) (hm₀ : hK.HasCompactHeightMajorant φ e σ) : S →ₗ[ℂ] (A → ℂ) where
  toFun f := U f.val
  map_add' f g := by
    funext y
    have hi := hK.integrable_compactHeightPacket_at φ e σ hφ₀ hm₀ f y
    have hj := hK.integrable_compactHeightPacket_at φ e σ hφ₀ hm₀ g y
    simp only [Pi.add_apply, compactHeightWavePacket, shiftedEisensteinWavePacket,
      compactHeightSpectralCoefficient_one, map_add, add_mul]
    simp only [compactHeightSpectralCoefficient_one] at hi hj
    exact integral_add hi hj
  map_smul' c f := by
    funext y
    simp only [Pi.smul_apply, compactHeightWavePacket, shiftedEisensteinWavePacket,
      compactHeightSpectralCoefficient_one, map_smul, RingHom.id_apply,
      smul_eq_mul, mul_assoc, integral_const_mul]

variable [Countable (ParabolicRationalCosets F p)]

include hφ hm in
/-- The rationally invariant packet defines a measurable representative on
the norm-one quotient and belongs to `L²` if its diagonal product is integrable. -/
theorem IsIwasawaCompact.memLp_compactHeightPacket (f : S)
    (hinv : IsLeftInvariantUnder F G (rationalSubgroup F G) (U f.val))
    (hi : Integrable (fun q : Q => U f.val q.out.val * conj (U f.val q.out.val)) μ) :
    MemLp (fun q : Q => U f.val q.out.val) 2 μ := by
  have hI := (hK.mellinWeightedSection_compactHeight φ e σ f.property.1 f.property.2).1
  have hc : Continuous (U f.val) := hK.continuous_shiftedEisensteinWavePacket φ hφ s₀ e₀
    volume _ hI hm
  have hq := continuous_normOneRationalRestriction hc hinv
  refine (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mpr (hi.norm.congr ?_)
  exact Filter.Eventually.of_forall fun q => by simp [normOneRationalRestriction, sq]

private theorem lift_packet_linear {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (W : S →ₗ[ℂ] (Y → ℂ)) (hw : ∀ f, MemLp (W f) 2 ν) :
    ∃ V : S →ₗ[ℂ] Lp ℂ 2 ν, (∀ f, V f =ᵐ[ν] W f) ∧
      ∀ f g, ⟪V f, V g⟫_ℂ = ∫ y, W g y * conj (W f y) ∂ν := by
  let V : S →ₗ[ℂ] Lp ℂ 2 ν := {
    toFun := fun f => (hw f).toLp (W f)
    map_add' := by
      intro f g
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_add W f g))
    map_smul' := by
      intro c f
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (map_smul W c f)) }
  have hv (f : S) : V f =ᵐ[ν] W f := (hw f).coeFn_toLp
  refine ⟨V, hv, fun f g => ?_⟩
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hv f, hv g] with y hy hy'
  rw [hy, hy', RCLike.inner_apply]

include hφ hm in
/-- The quotient `L²` realization of the linear packet map, including the
inner product formula for arbitrary pairs of profiles. -/
theorem IsIwasawaCompact.exists_compactHeightPacketL2
    (hinv : ∀ f : S, IsLeftInvariantUnder F G (rationalSubgroup F G) (U f.val))
    (hi : ∀ f : S, Integrable (fun q : Q => U f.val q.out.val * conj (U f.val q.out.val)) μ) :
    ∃ V : S →ₗ[ℂ] Lp ℂ 2 μ, (∀ f, V f =ᵐ[μ] fun q => U f.val q.out.val) ∧
      ∀ f g, ⟪V f, V g⟫_ℂ = ∫ q : Q, U g.val q.out.val * conj (U f.val q.out.val) ∂μ := by
  let W := hK.compactHeightPacketLinear φ e σ hφ hm
  let R : (A → ℂ) →ₗ[ℂ] (Q → ℂ) := {
    toFun := fun u q => u q.out.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact lift_packet_linear (ν := μ) (R.comp W)
    (fun f => hK.memLp_compactHeightPacket φ e σ hφ hm f (hinv f) (hi f))

end Langlands.Global.AdelicGroupPoints
