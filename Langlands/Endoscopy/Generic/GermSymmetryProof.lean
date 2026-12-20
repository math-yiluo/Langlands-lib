import Langlands.Endoscopy.Generic.GermSymmetry
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Equivariant square dilations of a local character germ -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
universe g i v o k

/-- A continuous linear automorphism preserving a nondegenerate bilinear form
preserves every additive Haar measure: under the identification of the space
with its dual given by the form, its dual map is its inverse, so its
determinant squares to one and the Haar modulus of the determinant is one. -/
private theorem isometryHaar {F Y : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [AddCommGroup Y]
    [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]
    (β : LinearMap.BilinForm F Y) (hn : β.Nondegenerate) (E : Y ≃L[F] Y)
    (h : ∀ x y, β (E x) (E y) = β x y) : MeasurePreserving E μ μ := by
  let i := β.toDual hn
  let e := E.toLinearEquiv
  have hi : e.toLinearMap.dualMap.comp (i.conj e.toLinearMap) = LinearMap.id := by
    ext L x
    change β (E (i.symm L)) (E x) = L x
    rw [h]
    exact congrArg (fun z : Module.Dual F Y => z x) (i.apply_symm_apply L)
  have hd := congrArg LinearMap.det hi
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_id,
    LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj] at hd
  let d := LinearEquiv.det e
  have hdd : d * d = 1 := by
    apply Units.ext
    simpa only [d, Units.val_mul, LinearEquiv.coe_det, Units.val_one] using hd
  let χ : Fˣ →* ℝ≥0 := distribHaarChar F
  have hχ : χ d = 1 := by
    have hs : χ d * χ d = 1 := by rw [← map_mul, hdd, map_one]
    apply NNReal.eq
    have hr : (χ d : ℝ) * (χ d : ℝ) = 1 := by exact_mod_cast hs
    exact (mul_self_inj_of_nonneg (χ d).coe_nonneg zero_le_one).mp (by simpa using hr)
  refine ⟨E.continuous.measurable, ?_⟩
  change μ.map e = μ
  rw [map_linearEquiv_addHaar, show distribHaarChar F d = 1 from hχ, inv_one, one_smul]

/-- For square-dilation charts `C` satisfying `A.Scaled t C`, pullback of a
Lie algebra test by `E⁻¹` is carried by `C n`, for all large `n`, to pullback
of the group test by `c⁻¹`, provided `E⁻¹ ∘ e⁻¹ = e⁻¹ ∘ c⁻¹` near the
identity. -/
theorem GermModel.Scaled.pullback_eq {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (c : G ≃ₜ* G)
    (E : A.Y ≃L[F] A.Y) (t : ℕ → Fˣ) (C : ℕ → SchwartzBruhat A.Y → SchwartzBruhat G)
    (hC : A.Scaled t C)
    (hnear : ∀ᶠ x in 𝓝 (1 : G), E.symm (A.e.symm x) = A.e.symm (c.symm x))
    (f : SchwartzBruhat A.Y) : ∀ᶠ n in atTop,
      C n (Hecke.TestFunction.pullback E.symm.toHomeomorph f) =
        Hecke.TestFunction.pullback c.symm.toHomeomorph (C n f) := by
  let τ := (Hecke.TestFunction.pullback E.symm.toHomeomorph).toLinearMap
  have ht : A.e.target ∈ 𝓝 (1 : G) := A.e.open_target.mem_nhds (A.one ▸ A.e.map_source A.zero)
  have hc : Tendsto c.symm (𝓝 (1 : G)) (𝓝 1) := by
    simpa only [map_one] using (show Continuous c.symm from c.symm.continuous).tendsto (1 : G)
  let V := {x : G | x ∈ A.e.target ∧ c.symm x ∈ A.e.target ∧
    E.symm (A.e.symm x) = A.e.symm (c.symm x)}
  have hv : V ∈ 𝓝 (1 : G) := inter_mem ht (inter_mem (hc ht) hnear)
  have hcv : c ⁻¹' V ∈ 𝓝 (1 : G) := by
    have hc' : Tendsto c (𝓝 (1 : G)) (𝓝 1) := by simpa only [map_one] using (show Continuous c from c.continuous).tendsto (1 : G)
    exact hc' hv
  filter_upwards [hC.1 (τ f), hC.1 f, hC.2 (τ f) V hv, hC.2 f (c ⁻¹' V) hcv] with n hτ hf hs hs'
  ext x
  change C n (τ f) x = C n f (c.symm x)
  by_cases hx : x ∈ V
  · obtain ⟨ha, hb, he⟩ := hx
    have h₁ := hτ.2.2 (A.e.symm x) (A.e.map_target ha)
    have h₂ := hf.2.2 (A.e.symm (c.symm x)) (A.e.map_target hb)
    rw [A.e.right_inv ha] at h₁
    rw [A.e.right_inv hb] at h₂
    rw [h₁, h₂]
    change _ * f (E.symm (((t n ^ 2)⁻¹ : Fˣ) • A.e.symm x)) =
      _ * f (((t n ^ 2)⁻¹ : Fˣ) • A.e.symm (c.symm x))
    simp only [Units.smul_def, map_smul, he]
  · have hcx : c.symm x ∉ c ⁻¹' V := by simpa using hx
    exact (Function.notMem_support.mp (mt (@hs x) hx)).trans
      (Function.notMem_support.mp (mt (@hs' (c.symm x)) hcx)).symm

/-- The symmetry of a germ model under `c` makes pullback by `E⁻¹` an action
on Lie algebra tests compatible with every sequence of scaled charts: it is
carried to pullback by `c⁻¹`, commutes with the Fourier transform of the
pairing and fixes every regular orbital distribution. -/
theorem germSymmetry : GermSymmetryStatement := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ μ _ I π O _ A c h
  obtain ⟨E, hnear, hβ, hreg⟩ := h
  let τ := (Hecke.TestFunction.pullback E.symm.toHomeomorph).toLinearMap
  refine ⟨τ, fun t C hC => ⟨?_, ?_, hreg⟩⟩
  · exact GermModel.Scaled.pullback_eq A c E t C hC hnear
  · intro f
    ext y
    let K : A.Y → ℂ := fun x => ψ.complex (A.β y x) * f (E.symm x)
    change (∫ x, K x ∂A.dY.measure) = ∫ x, ψ.complex (A.β (E.symm y) x) * f x ∂A.dY.measure
    have hp := isometryHaar A.dY.measure A.β A.nondeg E hβ
    rw [← hp.integral_comp E.toHomeomorph.toMeasurableEquiv.measurableEmbedding K]
    apply integral_congr_ae
    filter_upwards [] with x
    have he := hβ (E.symm y) x
    rw [E.apply_symm_apply] at he
    simp only [K, E.symm_apply_apply, he]

end Langlands.Endoscopy.Generic
