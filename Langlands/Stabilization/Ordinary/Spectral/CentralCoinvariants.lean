import Langlands.Representation.Hecke.CentralCharacterTest
import Langlands.HarmonicAnalysis.Distribution.RenardConvolutionDensityProof
import Langlands.Stabilization.Ordinary.Local.CentralProjectionProof
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The kernel of compact central projection -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Set Function

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)

include hZ hc in
private theorem exists_joint (k f : SchwartzBruhat G) (e : Z ≃ₜ Z)
    {w : Z → ℂ} (hw : IsLocallyConstant w) :
    ∃ K : SchwartzBruhat (G × Z), ∀ x z, K (x, z) = w z * (k x * f ((e z).val * x)) := by
  let p : G × Z → G × G := fun a => (a.1, a.1 * (e a.2).val)
  have hp : Topology.IsClosedEmbedding p :=
    (Homeomorph.shearMulRight G).isClosedEmbedding.comp
      ((Homeomorph.refl G).isClosedEmbedding.prodMap
        (hZ.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding))
  let F := SchwartzBruhat.tensor k f
  have hs : HasCompactSupport (F ∘ p) := by
    apply IsCompact.of_isClosed_subset (hp.isCompact_preimage F.hasCompactSupport)
      (isClosed_tsupport _)
    exact tsupport_comp_subset_preimage F hp.continuous
  refine ⟨⟨(w ∘ Prod.snd) * (F ∘ p), (hw.comp_continuous continuous_snd).mul
    (F.locallyConstant.comp_continuous hp.continuous), hs.mul_left⟩, ?_⟩
  intro x z
  change w z * (k x * f (x * (e z).val)) = _
  rw [Subgroup.mem_center_iff.mp (hc (e z).property) x]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [Z.Normal]
  [MeasurableSpace Z] [BorelSpace Z] (ω : SmoothUnitaryCharacter Z)
  (dz : Measure Z) [dz.IsHaarMeasure]

include hZ hc in
theorem exists_centralWindow (f : SchwartzBruhat G) :
    ∃ k : SchwartzBruhat G, ∀ x, f x ≠ 0 → (∫ z : Z, k (z.val⁻¹ * x) ∂dz) = 1 := by
  let : dz.IsMulRightInvariant := CentralCharacterTest.isMulRightInvariant_of_central dz hc
  let : dz.inv.IsHaarMeasure := {}
  let A := support (f : G → ℂ)
  have ho : IsClopen A := (f.locallyConstant.isClopen_fiber 0).compl
  have ha : IsCompact A := TestFunction.isCompact_support f
  let b := TestFunction.characteristic ho ha
  let ε : SmoothUnitaryCharacter Z := ⟨1, IsLocallyConstant.const 1⟩
  have he (z : Z) : (ε z : ℂ) = 1 := Circle.coe_one
  let d := CentralCharacterTest.average ε dz.inv hZ hc b
  have hd (x : G) : d x = ∫ z : Z, b (z.val⁻¹ * x) ∂dz := by
    simp only [d, CentralCharacterTest.average_apply, he, one_mul, Measure.inv_def]
    exact integral_map (μ := dz) (f := fun z : Z => b (z.val * x))
      measurable_inv.aemeasurable
      (b.continuous.comp (continuous_subtype_val.mul_const x)).aestronglyMeasurable
  have hi (z : Z) (x : G) : d (z.val⁻¹ * x) = d x := by
    change d ((z⁻¹ : Z).val * x) = _
    rw [d.equivariant, he, inv_one, one_mul]
  let k : SchwartzBruhat G := ⟨(b : G → ℂ) * (d : G → ℂ)⁻¹,
    b.locallyConstant.mul d.locallyConstant.inv, b.hasCompactSupport.mul_right⟩
  refine ⟨k, fun x hx => ?_⟩
  have hk (z : Z) : k (z.val⁻¹ * x) = b (z.val⁻¹ * x) * (d x)⁻¹ := by
    change b _ * (d (z.val⁻¹ * x))⁻¹ = _
    rw [hi]
  simp_rw [hk]
  rw [integral_mul_const, ← hd]
  apply mul_inv_cancel₀
  let S := (fun z : Z => z.val⁻¹ * x) ⁻¹' A
  have hs : IsOpen S := ho.isOpen.preimage (continuous_subtype_val.inv.mul_const x)
  have hsc : IsCompact S :=
    ((Homeomorph.mulRight x).isClosedEmbedding.comp
      ((Homeomorph.inv G).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal)).isCompact_preimage ha
  have hne : S.Nonempty := ⟨1, by simpa [S, A] using hx⟩
  have hpos : 0 < dz.real S := ENNReal.toReal_pos (hs.measure_pos dz hne).ne' hsc.measure_ne_top
  have hb (z : Z) : b (z.val⁻¹ * x) = S.indicator (fun _ => (1 : ℂ)) z := by
    rw [show b = _ from rfl, TestFunction.characteristic_apply]
    by_cases h : z ∈ S
    · rw [indicator_of_mem (show z.val⁻¹ * x ∈ A from h), indicator_of_mem h]
    · rw [indicator_of_notMem (show z.val⁻¹ * x ∉ A from h), indicator_of_notMem h]
  rw [hd]
  simp_rw [hb]
  rw [integral_indicator_const _ hs.measurableSet, Complex.real_smul, mul_one]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

theorem distribution_zero_of_average_zero (U : Distribution G)
    (hU : ∀ (z : Z) g, U (TestFunction.leftTranslate z.val g) = (ω z : ℂ) * U g)
    {f : SchwartzBruhat G} (hf : CentralCharacterTest.average ω dz hZ hc f = 0) :
    U f = 0 := by
  obtain ⟨k, hk⟩ := exists_centralWindow hZ hc dz f
  obtain ⟨A, hA⟩ := exists_joint hZ hc f k (Homeomorph.inv Z) (IsLocallyConstant.const (1 : ℂ))
  obtain ⟨B, hB⟩ := exists_joint hZ hc k f (Homeomorph.refl Z) ω.locallyConstant_complex
  have ha : SchwartzBruhat.partialIntegral A dz = f := by
    apply Hecke.TestFunction.ext
    intro x
    change (∫ z : Z, A (x, z) ∂dz) = f x
    simp_rw [hA, Function.const_apply, one_mul]
    rw [integral_const_mul]
    by_cases hx : f x = 0
    · rw [hx, zero_mul]
    · change f x * (∫ z : Z, k (z.val⁻¹ * x) ∂dz) = _
      rw [hk x hx, mul_one]
  have hb : SchwartzBruhat.partialIntegral B dz = 0 := by
    apply Hecke.TestFunction.ext
    intro x
    have h0 : (∫ z : Z, (ω z : ℂ) * f (z.val * x) ∂dz) = 0 :=
      congrArg (fun F : CentralCharacterTest Z ω => F x) hf
    change (∫ z : Z, B (x, z) ∂dz) = 0
    simp_rw [hB]
    change (∫ z : Z, (ω z : ℂ) * (k x * f (z.val * x)) ∂dz) = 0
    simp_rw [mul_left_comm (ω _ : ℂ) (k x)]
    rw [integral_const_mul, h0, mul_zero]
  suffices h : U (SchwartzBruhat.partialIntegral A dz) =
      U (SchwartzBruhat.partialIntegral B dz) by simpa [ha, hb] using h
  rw [Distribution.distribution_partialIntegral, Distribution.distribution_partialIntegral]
  apply integral_congr_ae
  filter_upwards with z
  have he : TestFunction.leftTranslate z.val (SchwartzBruhat.sliceFst B z) =
      (ω z : ℂ) • SchwartzBruhat.sliceFst A z := by
    apply Hecke.TestFunction.ext
    intro x
    change B (z.val⁻¹ * x, z) = (ω z : ℂ) * A (x, z)
    rw [hB, hA, Function.const_apply, one_mul]
    change (ω z : ℂ) * (k _ * f (z.val * (z.val⁻¹ * x))) =
      (ω z : ℂ) * (f x * k (z.val⁻¹ * x))
    rw [mul_inv_cancel_left, mul_comm (f x)]
  apply mul_left_cancel₀ (Circle.coe_ne_zero (ω z))
  rw [← hU z (SchwartzBruhat.sliceFst B z), he, map_smul, smul_eq_mul]

/-- Relations for the central character `ω` under left translation. -/
def centralRelations : Submodule ℂ (SchwartzBruhat G) :=
  Submodule.span ℂ {u | ∃ (z : Z) (f : SchwartzBruhat G),
    u = TestFunction.leftTranslate z.val f - (ω z : ℂ) • f}

theorem average_leftTranslate (z : Z) (f : SchwartzBruhat G) :
    CentralCharacterTest.average ω dz hZ hc (TestFunction.leftTranslate z.val f) =
      (ω z : ℂ) • CentralCharacterTest.average ω dz hZ hc f := by
  apply Subtype.ext
  funext x
  change _ = (ω z : ℂ) * CentralCharacterTest.average ω dz hZ hc f x
  have he := (CentralCharacterTest.average ω dz hZ hc f).equivariant (z⁻¹) x
  rw [ω.complex_inv, inv_inv] at he
  rw [← he, CentralCharacterTest.average_apply, CentralCharacterTest.average_apply]
  apply integral_congr_ae
  filter_upwards with w
  change _ * f (z.val⁻¹ * (w.val * x)) = _ * f (w.val * (z.val⁻¹ * x))
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (hc w.property) z.val⁻¹, mul_assoc]

theorem ker_average :
    LinearMap.ker (CentralCharacterTest.average ω dz hZ hc) = centralRelations ω := by
  apply le_antisymm
  · intro f hf
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ f).mp
    intro U hU
    refine distribution_zero_of_average_zero hZ hc ω dz U ?_ hf
    intro z g
    rw [Submodule.mem_dualAnnihilator] at hU
    have h := hU (TestFunction.leftTranslate z.val g - (ω z : ℂ) • g)
      (Submodule.subset_span ⟨z, g, rfl⟩)
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, average_leftTranslate, sub_self]

theorem average_surjective :
    Surjective (CentralCharacterTest.average ω dz hZ hc) := by
  intro f
  obtain ⟨g, hg, _⟩ := Local.centralProjection G Z hZ hc ω dz f
  exact ⟨g, hg⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (A : SchwartzBruhat G →ₗ[ℂ] V)
  (hA : ∀ (z : Z) f, A (TestFunction.leftTranslate z.val f) = (ω z : ℂ) • A f)

/-- Descend a linear map satisfying the central character relations to compact
tests modulo the center. -/
def descendCentral : CentralCharacterTest Z ω →ₗ[ℂ] V :=
  LinearMap.liftOfSurjective (average_surjective hZ hc ω dz) ⟨A, by
    rw [ker_average]
    apply Submodule.span_le.mpr
    rintro _ ⟨z, f, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hA, sub_self]⟩

theorem descendCentral_average (f : SchwartzBruhat G) :
    descendCentral hZ hc ω dz A hA (CentralCharacterTest.average ω dz hZ hc f) = A f :=
  LinearMap.equivOfSurjective_apply _ _

theorem descendCentral_unique (B : CentralCharacterTest Z ω →ₗ[ℂ] V)
    (hB : ∀ f, B (CentralCharacterTest.average ω dz hZ hc f) = A f) :
    B = descendCentral hZ hc ω dz A hA := by
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := average_surjective hZ hc ω dz f
  rw [hB, descendCentral_average]

end Langlands.Stabilization.Ordinary.Spectral
