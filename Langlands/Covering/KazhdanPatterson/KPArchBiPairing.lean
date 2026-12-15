import Langlands.Covering.KazhdanPatterson.KPArchBiAverage

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary

section
variable {B X : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
  [SecondCountableTopology B] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [T2Space X] (μ : Measure B) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
  (ρ : Measure X) [IsProbabilityMeasure ρ]

private theorem integral_average (A : X → B → B) (hA : Continuous (uncurry A))
    (hp : ∀ S : Set B, IsCompact S → ∃ T : Set B, IsCompact T ∧ ∀ x g, A x g ∈ S → g ∈ T)
    (ha : ∀ x (φ : B → ℂ), (∫ g, φ (A x g) ∂μ) = ∫ g, φ g ∂μ)
    {f b : B → ℂ} (hc : Continuous f) (hf : HasCompactSupport f) (hb : Continuous b)
    (hi : ∀ x g, b (A x g) = b g) :
    (∫ g, (∫ x, f (A x g) ∂ρ) * b g ∂μ) = ∫ g, f g * b g ∂μ := by
  have ht : Integrable (uncurry fun x g => f (A x g) * b g) (ρ.prod μ) := by
    apply ((hc.comp hA).mul (hb.comp continuous_snd)).integrable_of_hasCompactSupport
    obtain ⟨T, hT, hs⟩ := hp _ hf.isCompact
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hT) ?_
    rintro ⟨x,g⟩ h
    change f (A x g) * b g ≠ 0 at h
    exact ⟨mem_univ _, hs x g (subset_tsupport _ (left_ne_zero_of_mul h))⟩
  simp only [← integral_mul_const]
  rw [← integral_integral_swap ht]
  have he (x : X) : (∫ g, f (A x g) * b g ∂μ) = ∫ g, f g * b g ∂μ := by
    simpa only [hi] using ha x (fun g => f g * b g)
  simp only [he, integral_const, probReal_univ, one_smul]

end

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "e" => archimedeanGLCoordinates K 2
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace A := (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (e).toHomeomorph.isOpenEmbedding.locallyCompactSpace

private theorem sfinite_haar {B : Type*} [Group B] [TopologicalSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    (ν : Measure B) [ν.IsHaarMeasure] : SFinite ν := by infer_instance
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "Test" => SmoothCompactKernel K 2
variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace U] [BorelSpace U] in
theorem compact_mem (k : U) : compact P k ∈ standardInfiniteCompact K 2 := by
  have h := P.inclusion_mem_standardCompact (g := Unitary.toUnits k) k.property
  have he := P.coordinates_infinite_inclusion (Unitary.toUnits k)
  have hm := ((PrimitiveAdelicHeight.mem_standardCompact_iff K 2 _).mp h).1
  rw [show compact P k = _ from (congrArg (e).symm he.symm).trans
    ((e).symm_apply_apply _)]
  exact hm

/-- Continuous coefficients invariant on both sides under the chosen compact subgroup. -/
def BiInvariant (b : G → ℂ) : Prop :=
  Continuous b ∧ ∀ k l : U, ∀ g, b (compact P k * g * compact P l) = b g

theorem integral_biAverage_mul (f : Test) {b : G → ℂ} (hb : BiInvariant P b) :
    (∫ g, biAverage P f g * b g ∂μ) = ∫ g, f.val.val g * b g ∂μ := by
  have : SFinite μ := sfinite_haar μ
  have hk := continuous_compact P
  have ht := isCompact_range hk
  obtain ⟨hc,hf⟩ := leftAverage_continuous_compact P f
  have h1 : compact P 1 = 1 := by simp [compact]
  refine (integral_average μ (unitaryLaw P) (fun k g => g * compact P k)
    (continuous_snd.mul (hk.comp continuous_fst)) ?_ ?_ hc hf hb.1 ?_).trans ?_
  · intro S hS
    exact ⟨_, hS.mul ht.inv, fun k g hg => ⟨_, hg, _, inv_mem_inv.mpr (mem_range_self k),
      mul_inv_cancel_right _ _⟩⟩
  · intro k φ
    simpa only [move, upper_zero, one_mul] using integral_move P μ (0,k) φ
  · intro k g
    simpa only [h1, one_mul] using hb.2 1 k g
  · refine integral_average μ (unitaryLaw P) (fun k g => (compact P k)⁻¹ * g)
      ((hk.comp continuous_fst).inv.mul continuous_snd) ?_ (fun _ _ => integral_mul_left_eq_self _ _)
      (ArchimedeanGL.continuous K 2 f.val) f.property hb.1 ?_
    · intro S hS
      exact ⟨_, ht.mul hS, fun k g hg => ⟨_, mem_range_self k, _, hg, mul_inv_cancel_left _ _⟩⟩
    · intro k g
      simpa only [h1, mul_one, compact_inv] using hb.2 k⁻¹ 1 g

open scoped _root_.InnerProductSpace

theorem inner_integrated_biAverage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {π : G →* (E →L[ℂ] E)} (hπ : IsUnitaryRepresentation π)
    {f : Test} {T : E →L[ℂ] E} (hT : IsIntegratedOperator μ π f T)
    (x y : E) (hx : ∀ k : U, π (compact P k) x = x) (hy : ∀ k : U, π (compact P k) y = y) :
    ⟪y, T x⟫_ℂ = ∫ g, biAverage P f g * ⟪y, π g x⟫_ℂ ∂μ := by
  have hc : Continuous (fun z : G × E => π z.1 z.2) := hπ.1
  have ho : Continuous (fun g : G => π g x) := hc.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => f.val.val g • π g x) μ :=
    ((ArchimedeanGL.continuous K 2 f.val).smul ho).integrable_of_hasCompactSupport f.property.smul_right
  have hb : BiInvariant P (fun g => ⟪y, π g x⟫_ℂ) := by
    refine ⟨continuous_const.inner ho, ?_⟩
    intro k l g
    simp only [map_mul, mul_apply_eq_comp, hx]
    simpa only [hy] using hπ.2 (compact P k) y (π g x)
  rw [hT x, ← integral_inner hi, integral_biAverage_mul P μ f hb]
  simp only [inner_smul_right]

open NumberField
set_option maxHeartbeats 600000 in
theorem inner_ambient_biAverage [CompactSpace (AdeleQuotient K)] (V : Finset (Global.FinitePlace K))
    (f : Test) : ∀ x y,
    ⟪y, kpAmbientArchSquare K 1 V μ f x⟫_ℂ =
      ∫ g, biAverage P (correlation μ f) g *
        ⟪kpAmbientSphericalProjection K 1 V y, kpAmbientArchAction K 1 g
          (kpAmbientSphericalProjection K 1 V x)⟫_ℂ ∂μ := by
  intro x y
  let Q := kpAmbientSphericalSpace K 1 V
  let : CompleteSpace Q := ambientSphericalComplete K 1 V
  have h (z) (k : U) : kpAmbientArchAction K 1 (compact P k) (Q.starProjection z) =
      Q.starProjection z := by
    have hz : Q.starProjection z ∈ kpAmbientSphericalSpace K 1 V := Q.starProjection_apply_mem z
    exact hz.1 ⟨_, compact_mem P k⟩
  unfold kpAmbientArchSquare kpAmbientSphericalProjection
  rw [mul_apply_eq_comp, mul_apply_eq_comp,
    ← Submodule.inner_starProjection_left_eq_right]
  exact inner_integrated_biAverage P μ (kpAmbientArchAction_unitary K 1)
    (integratedKernel_isIntegratedOperator μ _ (kpAmbientArchAction_unitary K 1) (correlation μ f))
    _ _ (h x) (h y)

end Langlands.KazhdanPatterson.KPArchRadial
