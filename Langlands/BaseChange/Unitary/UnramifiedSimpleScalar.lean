import Langlands.BaseChange.Unitary.UnramifiedRankOneLimit
import Langlands.BaseChange.Unitary.UnramifiedSimpleTestSection

/-! # The simple reflection scalar criterion -/

noncomputable section
open Filter Topology MeasureTheory
namespace Langlands.BaseChange.Unitary.PrincipalSeries

private lemma indicator_integral_ne_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [Measure.IsOpenPosMeasure μ] {H : X → ℂ} {x : X}
    (hc : Continuous H) (hi : Integrable H μ) (hx : H x = 1)
    (hv : ∀ y, H y ≠ 0 → H y = 1) : (∫ y, H y ∂μ) ≠ 0 := by
  have hp := integral_pos_of_integrable_nonneg_nonzero (x := x) hc.norm hi.norm
    (fun y => norm_nonneg _) (by simp [hx])
  have he : ∀ y, H y = (‖H y‖ : ℂ) := by
    intro y
    by_cases h : H y = 0
    · simp [h]
    · simp [hv y h]
  rw [show (∫ y, H y ∂μ) = ∫ y, (‖H y‖ : ℂ) ∂μ by
    exact integral_congr_ae (Eventually.of_forall he), integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

universe u
variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The simple reflection criterion needs normalization along just one deformation. -/
theorem simple_normalized_scalar_iff (hg : UnramifiedSimpleCellGeometry R M D)
    (hI : UnramifiedSimpleCellIntegral R M D) {χ : B.UnramifiedCharacter} (hχ : χ.IsUnitary)
    {i : Fin R.count} (hi : i ∈ R.simple) (hinv : R.inversions (R.reflection i) = {i})
    {A : Endomorphism χ} (hA : IsNormalizedSelfIntertwiner R χ (R.reflection i) A) :
    (∃ z : ℂ, A = z • Representation.IntertwiningMap.id _) ↔ RankOneScalar R χ i := by
  obtain ⟨n, hn, h⟩ := eval_simple_normalized hI hχ hi hinv hA
  let U := B.intertwiningRadical n
  let _ : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
  let du := BorelData.compactOpenHaar
    (BorelData.restrictLevel B.level U (B.isClosed_intertwiningRadical n))
  rw [← (RootData.tendsto_inv_simple_c hχ hinv 0).2]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨f, hf, hw, hv⟩ := exists_simple_test_section hg χ hi hn
    obtain ⟨hint, he⟩ := h f hf
    let H := fun x : U => B.eval χ f ((n.element : G)⁻¹ * x)
    have hl : IsLocallyConstant (B.eval χ f) := Induction.eval_isLocallyConstant B.borel.P
      (B.trivialRadical.inducingRepresentation χ.smoothCharacter.toSmoothRep.representation) f
    have hc : Continuous H := hl.continuous.comp (continuous_const.mul continuous_subtype_val)
    have : Measure.IsOpenPosMeasure du := by unfold du BorelData.compactOpenHaar; infer_instance
    have hnz := indicator_integral_ne_zero (μ := du) (x := 1) hc hint (by simp [H, hw]) hv
    change z * B.eval χ f 1 = _ at he
    rw [hf, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hnz
  · intro hz
    apply scalar_of_eval_kernel
    intro f hf
    rw [(h f hf).2, hz, zero_mul]

end Langlands.BaseChange.Unitary.PrincipalSeries
