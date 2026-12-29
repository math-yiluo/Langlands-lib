import Langlands.Stabilization.Ordinary.Spectral.SourceTraceComponent

/-! # Cutting a spectral test space by its local height classes -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open CategoryTheory Langlands.GroupScheme Langlands.Endoscopy.GeometricTransfer
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (q : SourceHeightQuotient C)

/-- Cut by an entire class of heights modulo the prescribed period group. -/
def sourceHeightCut : Module.End ℂ C.compactTests :=
  (centralCut (twistedHeight X.α) C.Z C.ζ ((ordinaryLogEquiv X.D.reductive hα).symm q.out)).comp
    C.includeCompact

theorem sourceHeightCut_apply (f : C.compactTests) (x : rationalPoints X.G) :
    (sourceHeightCut C hα q f).val.val x = if sourceHeightClass C x = q then f.val.val x else 0 := by
  let D := twistedHeight X.α
  let l := ordinaryLogEquiv X.D.reductive hα
  have hp : IsHeightProjection D C.Z ((sourceHeightProjection C) ∘ l) := by
    intro a b
    rw [Function.comp_apply, Function.comp_apply, sourceHeightProjection_spec]
    refine exists_congr fun z => ?_
    rw [← ordinaryLogEquiv_linear hα z.val, ← map_add l, EmbeddingLike.apply_eq_iff_eq]
  have he : D.height x ∈ centralSaturation D C.Z id {l.symm q.out} ↔ sourceHeightClass C x = q := by
    rw [hp.mem_saturation, Function.comp_apply, Function.comp_apply, l.apply_symm_apply,
      show sourceHeightProjection C q.out = q from Quotient.out_eq q]
    change sourceHeightProjection C (ordinaryLogEquiv X.D.reductive hα
      ((twistedHeight X.α).height x)) = q ↔ _
    rw [ordinaryLogEquiv_height]
    rfl
  change (centralSaturation D C.Z id {l.symm q.out}).indicator (1 : HeightImage X.α → ℂ)
      (D.height x) * f.val.val x = _
  by_cases h : sourceHeightClass C x = q
  · rw [Set.indicator_of_mem (he.mpr h), Pi.one_apply, one_mul, ite_eq_left h]
  · rw [Set.indicator_of_notMem (mt he.mp h), zero_mul, ite_eq_right h]

theorem finite_sourceHeightClasses (f : C.compactTests) :
    (sourceHeightClass C '' Function.support f.val.val).Finite := by
  obtain ⟨S, hc, hs⟩ := (mem_centralCompact.mp f.property).2
  let D := ordinaryChart X.D.reductive
  refine ((finite_height_image D hc).image (sourceHeightProjection C)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, y, hy, he⟩ := hs (subset_tsupport _ hx)
  change z * y = x at he
  refine ⟨D.height y, ⟨y, hy, rfl⟩, (sourceHeightProjection_spec C _ (D.height x)).mpr
    ⟨⟨z, hz⟩, ?_⟩⟩
  rw [← he]
  exact (height_mul_left D z y).symm

theorem sourceHeightCut_support (f : C.compactTests) {x : rationalPoints X.G}
    (hx : sourceHeightClass C x ≠ q) : (sourceHeightCut C hα q f).val.val x = 0 := by
  rw [sourceHeightCut_apply, ite_eq_right hx]

theorem sourceHeightCut_sum (f : C.compactTests) {s : Finset (SourceHeightQuotient C)}
    (hs : sourceHeightClass C '' Function.support f.val.val ⊆ s) :
    ∑ r ∈ s, sourceHeightCut C hα r f = f := by
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  let ev : C.compactTests →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp ((twistedHeight X.α).ac.subtype.comp C.compactTests.subtype)
  change ev (∑ r ∈ s, sourceHeightCut C hα r f) = f.val.val x
  rw [map_sum, Finset.sum_eq_single (sourceHeightClass C x)]
  · exact (sourceHeightCut_apply C hα _ f x).trans (ite_eq_left rfl)
  · exact fun r _ hr => sourceHeightCut_support C hα r f (Ne.symm hr)
  · intro hn
    have hx : f.val.val x = 0 := by
      by_contra he
      exact hn (hs ⟨x, he, rfl⟩)
    exact (sourceHeightCut_apply C hα _ f x).trans ((ite_eq_left rfl).trans hx)

theorem sourceClassSlice_cut (r : SourceHeightQuotient C) (f : C.compactTests) :
    sourceClassSlice C hα q (sourceHeightCut C hα r f) =
      if q = r then sourceClassSlice C hα q f else 0 := by
  apply Subtype.ext
  funext x
  have he (hx : (ordinaryChart X.D.reductive).height x = q.out) : sourceHeightClass C x = q := by
    unfold sourceHeightClass
    rw [hx]
    exact Quotient.out_eq q
  change sourceClassSlice C hα q (sourceHeightCut C hα r f) x = _
  rw [sourceClassSlice_apply, sourceHeightCut_apply]
  by_cases hx : (ordinaryChart X.D.reductive).height x = q.out
  · rw [he hx]
    split <;> simp [sourceClassSlice_apply]
  · by_cases hqr : q = r
    · rw [ite_eq_left hqr]
      simp [sourceClassSlice_apply, point, hx]
    · rw [ite_eq_right hqr]
      change _ = 0
      simp [point, hx]

/-- Off-component spectral rows defining the initial space, before a height is fixed. -/
def sourceSpectralTests (outside : Set (C.compactTests →ₗ[ℂ] ℂ)) : Submodule ℂ C.compactTests :=
  ⨅ U ∈ outside, LinearMap.ker U

theorem mem_sourceSpectralTests {outside : Set (C.compactTests →ₗ[ℂ] ℂ)} {f : C.compactTests} :
    f ∈ sourceSpectralTests C outside ↔ ∀ U ∈ outside, U f = 0 := by
  simp only [sourceSpectralTests, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Stability under enough height multipliers to distinguish every two classes. -/
def SeparatesSourceHeights (A : Submodule ℂ C.compactTests) : Prop :=
  ∀ q r : SourceHeightQuotient C, q ≠ r → ∃ d : SourceHeightQuotient C → ℂ, d q ≠ d r ∧
    ∀ f ∈ A, ∃ g ∈ A, ∀ x, g.val.val x = d (sourceHeightClass C x) * f.val.val x

theorem sourceHeightCut_mem {A : Submodule ℂ C.compactTests} (ha : SeparatesSourceHeights C A)
    {f : C.compactTests} (hf : f ∈ A) : sourceHeightCut C hα q f ∈ A := by
  have hi (s : Finset (SourceHeightQuotient C)) : ∃ g ∈ A,
      (∀ x, sourceHeightClass C x = q → g.val.val x = f.val.val x) ∧
      (∀ x, sourceHeightClass C x ≠ q → sourceHeightClass C x ∈ s → g.val.val x = 0) ∧
      (∀ x, f.val.val x = 0 → g.val.val x = 0) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨f, hf, fun _ _ => rfl, fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ hx => hx⟩
    | @insert r s hr ih =>
      obtain ⟨g, hg, he, hz, hs⟩ := ih
      by_cases h : q = r
      · refine ⟨g, hg, he, fun x hx hx' => hz _ hx ?_, hs⟩
        exact (Finset.mem_insert.mp hx').resolve_left (h ▸ hx)
      obtain ⟨d, hd, hl⟩ := ha q r h
      obtain ⟨u, hu, heq⟩ := hl g hg
      let w := (d q - d r)⁻¹ • (u + (-d r) • g)
      have hw (x : rationalPoints X.G) : w.val.val x =
          (d q - d r)⁻¹ * (d (sourceHeightClass C x) - d r) * g.val.val x := by
        change (d q - d r)⁻¹ * (u.val.val x + (-d r) * g.val.val x) = _
        rw [heq]
        ring
      refine ⟨w, A.smul_mem _ (A.add_mem hu (A.smul_mem _ hg)), ?_, ?_, ?_⟩
      · intro x hx
        rw [hw, hx, inv_mul_cancel₀ (sub_ne_zero.mpr hd), one_mul, he _ hx]
      · intro x hx hx'
        rw [hw]
        rcases Finset.mem_insert.mp hx' with hx' | hx'
        · rw [hx', sub_self, mul_zero, zero_mul]
        · rw [hz _ hx hx', mul_zero]
      · intro x hx
        rw [hw, hs _ hx, mul_zero]
  obtain ⟨g, hg, he, hz, hs⟩ := hi (finite_sourceHeightClasses C f).toFinset
  have heq : sourceHeightCut C hα q f = g := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    rw [sourceHeightCut_apply]
    split
    · exact (he _ ‹_›).symm
    · rename_i hx
      by_cases h : f.val.val x = 0
      · exact (hs _ h).symm
      · exact (hz x hx ((finite_sourceHeightClasses C f).mem_toFinset.mpr ⟨x, h, rfl⟩)).symm
  rwa [heq]

include hα in
theorem sourceSpectralTests_eq_iSup (outside : Set (C.compactTests →ₗ[ℂ] ℂ))
    (ha : SeparatesSourceHeights C (sourceSpectralTests C outside)) :
    sourceSpectralTests C outside = ⨆ q, sourceTraceComponent C q outside := by
  apply le_antisymm
  · intro f hf
    rw [← sourceHeightCut_sum C hα f (s := (finite_sourceHeightClasses C f).toFinset)
      (fun _ hx => (finite_sourceHeightClasses C f).mem_toFinset.mpr hx)]
    refine Submodule.sum_mem _ fun r _ => Submodule.mem_iSup_of_mem r ?_
    exact ⟨fun _ hx => sourceHeightCut_support C hα r f hx,
      (mem_sourceSpectralTests C).mp (sourceHeightCut_mem C hα r ha hf)⟩
  · exact iSup_le fun _ _ hf => (mem_sourceSpectralTests C).mpr hf.2

end Langlands.Stabilization.Ordinary.Spectral
