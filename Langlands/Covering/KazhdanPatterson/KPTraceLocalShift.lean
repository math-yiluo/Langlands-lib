import Langlands.Covering.KazhdanPatterson.KPTraceLocalScalars
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement

/-! # Local stability under small scalar shifts -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter _root_.Topology JacquetLanglands BaseChange MeasureTheory
open GeneralLinear (scalar)
open private eventually_irreducible_pow_shift from Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre

variable {F : Type} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "M" => Matrix (Fin r) (Fin r) F

/-- The second invertible matrix is obtained by adding `c` times the identity. -/
def kpTraceShift (x y : G) (c : F) : Prop := y.val = x.val + algebraMap F M c

theorem kpTraceShift.symm {x y : G} {c : F} (h : kpTraceShift x y c) : kpTraceShift y x (-c) := by
  unfold kpTraceShift at *
  rw [h, map_neg, add_neg_cancel_right]

theorem kpTraceShift.conj {x y : G} {c : F} (h : kpTraceShift x y c) (g : G) :
    kpTraceShift (g⁻¹ * x * g) (g⁻¹ * y * g) c := by
  unfold kpTraceShift at *
  simp only [Units.val_mul, h, mul_add, add_mul]
  rw [← Algebra.commutes c (g⁻¹).val, mul_assoc (algebraMap F M c),
    show (g⁻¹).val * g.val = 1 from g.inv_val, mul_one]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem uniform_shift {B : Set Fˣ} (hb : IsCompact B) {V : Set G} (hv : IsCompact V)
    {f : G → ℂ} (hf : IsLocallyConstant f) :
    ∀ᶠ c : F in 𝓝 0, ∀ a ∈ B, ∀ x y : G, scalar a * x ∈ V → kpTraceShift x y c →
      f (scalar a * y) = f (scalar a * x) := by
  let t (z : F × Fˣ × G) : M := z.2.2.val + (scalar z.2.1 : G).val * algebraMap F M z.1
  have ht : Continuous t := by
    have hc : Continuous (algebraMap F M) := by
      change Continuous (fun c : F => algebraMap F M c)
      simp only [Algebra.algebraMap_eq_smul_one]
      exact continuous_id.smul continuous_const
    exact (Units.continuous_val.comp continuous_snd.snd).add
      ((Units.continuous_val.comp (GeneralLinear.scalarContinuous.continuous.comp continuous_snd.fst)).mul
        (hc.comp continuous_fst))
  let W := {z : F × Fˣ × G | ∃ y : G, y.val = t z ∧ f y = f z.2.2}
  have hW : ({0} : Set F) ×ˢ (B ×ˢ V) ⊆ interior W := by
    rintro ⟨c, a, g⟩ ⟨(rfl : c = 0), _⟩
    let U := {y : G | f y = f g}
    have ho := (isOpenEmbedding_generalLinearVal F F r).isOpenMap U (hf.isOpen_fiber _)
    have hm : t (0, a, g) ∈ Units.val '' U := ⟨g, rfl, by simp [t]⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [ht.continuousAt (ho.mem_nhds hm),
      (continuous_snd.snd : Continuous (fun z : F × Fˣ × G => z.2.2)).continuousAt
        (show U ∈ 𝓝 (0, a, g).2.2 from hf.eventually_eq g)] with z hz hz'
    obtain ⟨y, hy, he⟩ := hz
    exact ⟨y, he, (show f y = f g from hy).trans (show f z.2.2 = f g from hz').symm⟩
  obtain ⟨U, _, ho, _, h0, hBV, hsub⟩ := generalized_tube_lemma isCompact_singleton (hb.prod hv)
    isOpen_interior hW
  filter_upwards [ho.mem_nhds (h0 (Set.mem_singleton _))] with c hc a ha x y hx hy
  obtain ⟨z, hz, he⟩ := (show (c, a, scalar a * x) ∈ W from interior_subset (hsub ⟨hc, hBV ⟨ha, hx⟩⟩))
  have hzy : z = scalar a * y := Units.ext (by
    rw [hz, Units.val_mul, show y.val = _ from hy, mul_add]
    rfl)
  exact hzy ▸ (show f z = f (scalar a * x) from he)

variable [CharZero F]

theorem kpTraceShift_stable (hr : 0 < r) (x : G) {U : Set G} (hu : IsCompact U) (hx : x ∈ U)
    {f : G → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∀ᶠ c : F in 𝓝 0, ∀ y ∈ U, kpTraceShift x y c → ∀ (a : Fˣ) (g : G),
      f (scalar a * (g⁻¹ * y * g)) = f (scalar a * (g⁻¹ * x * g)) := by
  have h := uniform_shift (isCompact_kpTraceScalarBound hr hu hfc) hfc hf
  filter_upwards [h, (continuous_neg.tendsto (0 : F)).eventually (by simpa using h)] with c hc hc' y hy he a g
  by_cases h₁ : scalar a * (g⁻¹ * x * g) ∈ tsupport f
  · exact hc a (kpTraceScalarBound_mem hx g h₁) _ _ h₁ (he.conj g)
  by_cases h₂ : scalar a * (g⁻¹ * y * g) ∈ tsupport f
  · exact (hc' a (kpTraceScalarBound_mem hy g h₂) _ _ h₂ (he.symm.conj g)).symm
  rw [image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂]

/-- A regular elliptic element can be shifted inside any neighborhood to have
regular elliptic power, preserving the central average at every conjugate. -/
theorem exists_kpTraceShift [NeZero n] (hr : 0 < r) (x : G) (hx : IsRegularElliptic x)
    {V : Set G} (hv : V ∈ 𝓝 x) [MeasurableSpace Fˣ] (μ : Measure Fˣ) (ω : Fˣ →* ℂˣ)
    {f : G → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    ∃ (y : G) (c : F), y ∈ V ∧ kpTraceShift x y c ∧ IsRegularElliptic (y ^ n) ∧
      ∀ g : G, glCentralAverage μ ω f (g⁻¹ * y * g) = glCentralAverage μ ω f (g⁻¹ * x * g) := by
  have := LocalFieldTopology.t2Space F
  have := LocalField.nhdsNE_zero_neBot F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  obtain ⟨U, hu, hm⟩ := exists_compact_mem_nhds x
  have hc : Continuous (fun c : F => x.val + algebraMap F M c) := by
    apply continuous_const.add
    change Continuous (fun c : F => algebraMap F M c)
    simp only [Algebra.algebraMap_eq_smul_one]
    exact continuous_id.smul continuous_const
  have ho := (isOpenEmbedding_generalLinearVal F F r).isOpenMap.image_mem_nhds (inter_mem hv hm)
  have he : ∀ᶠ c : F in 𝓝[≠] (0 : F), x.val + algebraMap F M c ∈ Units.val '' (V ∩ U) :=
    hc.continuousWithinAt.eventually (by simpa only [map_zero, add_zero] using (eventually_mem_set.mpr ho))
  obtain ⟨c, ⟨y, ⟨hy, hy'⟩, hxy⟩, hstab, hir⟩ := (he.and
    (((kpTraceShift_stable hr x hu (mem_of_mem_nhds hm) hf hfc).filter_mono nhdsWithin_le_nhds).and
      ((eventually_irreducible_pow_shift (n := n) x hx).filter_mono (nhdsNE_le_cofinite 0)))).exists
  have hp : Irreducible (y ^ n).val.charpoly := by rw [Units.val_pow_eq_pow_val, hxy]; exact hir
  refine ⟨y, c, hy, hxy, ⟨hp.separable, hp⟩, ?_⟩
  intro g
  exact integral_congr_ae (Eventually.of_forall fun a => congrArg (· * (ω a : ℂ)) (hstab y hy' hxy a g))

end Langlands.KazhdanPatterson
