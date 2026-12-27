import Langlands.Stabilization.Ordinary.Spectral.KernelComparison
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Detecting unitary classes by a separating family of compact kernels. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 95000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w

variable {G : Type u} [TopologicalSpace G] [Group G] {ι : Type*}

/-- The linear span of the kernels is a point-separating algebra under
pointwise multiplication and conjugation, nonvanishing at the identity. -/
structure KernelAlgebra (k : ι → C_c(G, ℂ)) : Prop where
  at_one : ∃ f ∈ Submodule.span ℂ (range k), f 1 ≠ 0
  separate : ∀ x y : G, x ≠ y → ∃ f ∈ Submodule.span ℂ (range k), f x ≠ f y
  mul : ∀ f ∈ Submodule.span ℂ (range k), ∀ g ∈ Submodule.span ℂ (range k),
    f * g ∈ Submodule.span ℂ (range k)
  conj : ∀ f ∈ Submodule.span ℂ (range k), star f ∈ Submodule.span ℂ (range k)

namespace KernelAlgebra

variable {k : ι → C_c(G, ℂ)} (H : KernelAlgebra k)

private def unital (s : Set G) : StarSubalgebra ℂ C(↥s, ℂ) where
  carrier := {q | ∃ c : ℂ, ∃ f ∈ Submodule.span ℂ (range k), ∀ x : s, q x = c + f x}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, fun x => by simp⟩
  one_mem' := ⟨1, 0, Submodule.zero_mem _, fun x => by simp⟩
  algebraMap_mem' c := ⟨c, 0, Submodule.zero_mem _, fun x => by
    change c = c + 0
    rw [add_zero]⟩
  add_mem' := by
    rintro a b ⟨c,f,hf,ha⟩ ⟨d,g,hg,hb⟩
    refine ⟨c + d, f + g, Submodule.add_mem _ hf hg, fun x => ?_⟩
    change a x + b x = c + d + (f x + g x)
    rw [ha, hb]
    ring
  mul_mem' := by
    rintro a b ⟨c,f,hf,ha⟩ ⟨d,g,hg,hb⟩
    let V := Submodule.span ℂ (range k)
    refine ⟨c * d, c • g + d • f + f * g,
      V.add_mem (V.add_mem (V.smul_mem c hg) (V.smul_mem d hf)) (H.mul f hf g hg), fun x => ?_⟩
    change a x * b x = c * d + (c * g x + d * f x + f x * g x)
    rw [ha, hb]
    ring
  star_mem' := by
    rintro a ⟨c,f,hf,ha⟩
    refine ⟨star c, star f, H.conj f hf, fun x => ?_⟩
    change star (a x) = star c + star (f x)
    rw [ha, star_add]

include H

theorem approximate {u : C_c(G, ℂ)} (hu : u ∈ Submodule.span ℂ (range k))
    (f : C_c(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℂ (range k), ∀ y, ‖f y * u y - g y‖ ≤ ε * ‖u y‖ := by
  let s := tsupport u
  have : CompactSpace s := isCompact_iff_compactSpace.mp u.hasCompactSupport
  let restrict (a : C_c(G, ℂ)) : C(↥s, ℂ) := ⟨fun x => a x, a.continuous.comp continuous_subtype_val⟩
  let A := H.unital s
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨a,ha,hxy⟩ := H.separate x y (fun e => h (Subtype.ext e))
    exact ⟨_, ⟨restrict a, ⟨0, a, ha, fun z => (zero_add _).symm⟩, rfl⟩, hxy⟩
  have hcl : restrict f ∈ closure (A : Set C(↥s, ℂ)) := by
    change restrict f ∈ A.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A sep]
    trivial
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨c,a,ha,he⟩ := hq
  refine ⟨c • u + a * u, Submodule.add_mem _ (Submodule.smul_mem _ c hu) (H.mul a ha u hu),
    fun y => ?_⟩
  change ‖f y * u y - (c * u y + a y * u y)‖ ≤ _
  by_cases hy : y ∈ s
  · have h := (ContinuousMap.dist_apply_le_dist (f := restrict f) (g := q) ⟨y,hy⟩).trans hd.le
    rw [dist_eq_norm, he] at h
    rw [← add_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hy]

variable [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]

theorem vanishes_at_one {φ : G → ℂ} (hc : Continuous φ)
    (hz : ∀ g ∈ Submodule.span ℂ (range k), (∫ y, g y * φ y ∂dg) = 0) : φ 1 = 0 := by
  obtain ⟨u, hu, hu1⟩ := H.at_one
  have hi (a : C_c(G, ℂ)) : Integrable (fun y => a y * φ y) dg :=
    (a.continuous.mul hc).integrable_of_hasCompactSupport a.hasCompactSupport.mul_right
  suffices ∀ f : C_c(G, ℂ), (∫ y, f y • (u y * φ y) ∂dg) ∈ (⊥ : Submodule ℂ ℂ) by
    have h := UnitaryOrbit.mem_of_integrals dg (⊥ : Submodule ℂ ℂ) (u.continuous.mul hc) this 1
    exact (mul_eq_zero.mp ((Submodule.mem_bot ℂ).mp h)).resolve_left hu1
  intro f
  apply (Submodule.mem_bot ℂ).mpr
  simp only [smul_eq_mul, ← mul_assoc]
  let z := ∫ y, (f * u) y * φ y ∂dg
  let B := ∫ y, ‖u y * φ y‖ ∂dg
  have hb : 0 ≤ B := integral_nonneg fun y => norm_nonneg _
  change z = 0
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  let ε := ‖z‖ / (B + 1)
  have he : 0 < ε := div_pos hp (by positivity)
  obtain ⟨g,hg,ha⟩ := H.approximate hu f he
  have hle : ‖z‖ ≤ ε * B := by
    dsimp only [z, B]
    rw [← sub_zero (∫ y, (f * u) y * φ y ∂dg), ← hz g hg, ← integral_sub (hi _) (hi _),
      ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono ((hi _).sub (hi _)).norm ((hi u).norm.const_mul ε) ?_)
    intro y
    change ‖f y * u y * φ y - g y * φ y‖ ≤ ε * ‖u y * φ y‖
    rw [← sub_mul, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha y) (norm_nonneg _)
  have heq : ε * (B + 1) = ‖z‖ := div_mul_cancel₀ _ (by positivity)
  linarith

theorem detects [SecondCountableTopology G] (π : UnitaryClass.{u,v} G) :
    ∃ i, π.integratedLinear dg (k i) ≠ 0 := by
  by_contra! hz
  have hker : Submodule.span ℂ (range k) ≤ LinearMap.ker (π.integratedLinear dg) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hz i)
  have := (UnitaryOrbit.irreducible π.model).1
  obtain ⟨x,hx⟩ := exists_ne (0 : π.model.P.space)
  have hc : Continuous (fun y => π.model.act y x) :=
    continuous_induced_rng.mpr (π.model.continuous x.val)
  have h : ⟪x,π.model.act 1 x⟫_ℂ = 0 := by
    apply H.vanishes_at_one dg (continuous_const.inner hc)
    intro g hg
    have hi : Integrable (fun y => g y • π.model.act y x) dg :=
      (g.continuous.smul hc).integrable_of_hasCompactSupport g.hasCompactSupport.smul_right
    have hzero : π.model.integrated dg g x = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp (hker hg)) x
    rw [UnitaryModel.integrated_apply] at hzero
    have hpair : ⟪x, ∫ y, g y • π.model.act y x ∂dg⟫_ℂ = 0 := by
      rw [hzero, inner_zero_right]
    rw [← integral_inner hi] at hpair
    simpa only [inner_smul_right] using hpair
  change ⟪x,UnitaryOrbit.action π.model 1 x⟫_ℂ = 0 at h
  rw [map_one] at h
  exact (inner_self_ne_zero.mpr hx) h

end KernelAlgebra

namespace UnitaryExpansion

open LeviInputs.Level
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

theorem kernelCover_of_algebra (K : ι → LevelKernel (E.ops.measures S.ambient))
    (H : KernelAlgebra (fun i => (K i).kernel))
    (bounded : ∀ i, ∃ N : ℕ, ∀ᵐ π ∂E.properμ,
      Module.finrank ℂ (π.val.integratedLinear (E.ops.measures S.ambient).dg (K i).kernel).range ≤ N)
    (borel : ∀ i b, Measurable (E.transform ((K i).test b)))
    (continuous : ∀ i b M (h : M < S.ambient) (ρ : E.families.disc M),
      Continuous (E.families.inducedValue h.le (E.transform ((K i).test b)) ρ)) :
    E.KernelCover K where
  detects π _ := by
    have := (E.ops.measures S.ambient).lc
    exact H.detects (E.ops.measures S.ambient).dg π.val
  bounded := bounded
  borel := borel
  continuous := continuous

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
