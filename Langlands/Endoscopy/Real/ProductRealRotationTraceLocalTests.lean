import Langlands.Endoscopy.Real.ProductRealRotationTraceRestriction

/-! # Detecting restricted traces by smooth tests on open sets -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {X : F.OrientedClasses.{u,v,w} μ φ} {U V : UnitaryLift α X.out.val}
  {S : Set R.zeroGroup} {c : R.zeroGroup → ℂ}

open scoped ContDiff Manifold
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Smooth tests with compact support inside `S` on the norm-one subgroup. -/
def sliceTests (S : Set R.zeroGroup) : Set (TestFunction R 1) :=
  {f | tsupport (fun g : R.zeroGroup => f.val g) ⊆ S}

/-- Pair a scalar with a test on the norm-one subgroup. -/
def slicePairing (μ : Measure R.zeroGroup) (c : R.zeroGroup → ℂ) (f : TestFunction R 1) : ℂ :=
  ∫ g : R.zeroGroup, f.val g * c g ∂μ

/-- Existence of a global density, including absolute convergence on every test. -/
def HasSliceDensity (μ : Measure R.zeroGroup) (T : TestFunction R 1 → ℂ) : Prop :=
  ∃ b : R.zeroGroup → ℂ, ∀ f, TraceIntegral μ (fun g => f.val g * b g) (T f)

variable [IsLocallyFiniteMeasure μ]

theorem integrable_sliceTest (hc : ContinuousOn c S) {f : TestFunction R 1}
    (hf : f ∈ sliceTests S) : Integrable (fun g : R.zeroGroup => f.val g * c g) μ := by
  have : T2Space G := R.t2Space
  let := R.expChartedSpace
  obtain ⟨hφ,hK,_⟩ := (mem_testFunction R).mp f.property
  have h : Continuous (fun g : R.zeroGroup => f.val g) := hφ.continuous.comp continuous_subtype_val
  have hsub : Function.support (fun g : R.zeroGroup => f.val g * c g) ⊆
      tsupport (fun g : R.zeroGroup => f.val g) := by
    intro g hg
    apply subset_tsupport
    exact fun he => hg (mul_eq_zero_of_left he _)
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp
    ((h.continuousOn.mul (hc.mono hf)).integrableOn_compact hK)

theorem ae_eq_of_sliceTests (hR : R.IsInnerType) (hS : IsOpen S) (hc : ContinuousOn c S)
    {b : R.zeroGroup → ℂ} (hb : LocallyIntegrable b μ)
    (he : ∀ f ∈ sliceTests S, slicePairing μ b f = slicePairing μ c f) :
    b =ᵐ[μ.restrict S] c := by
  let := (R.zeroReductive hR).expChartedSpace
  have : IsManifold 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) ∞ R.zeroGroup :=
    (R.zeroReductive hR).isManifold ∞
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hl := (hb.locallyIntegrableOn S).sub (hc.locallyIntegrableOn hS.measurableSet)
  rw [Filter.EventuallyEq,ae_restrict_iff' hS.measurableSet]
  suffices hz : ∀ᵐ g ∂μ, g ∈ S → (b - c) g = 0 from
    hz.mono fun g hg hs => sub_eq_zero.mp (hg hs)
  refine hS.ae_eq_zero_of_integral_contMDiff_smul_eq_zero
    𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) hl ?_
  intro k hk hkc hks
  have hf := ofReal_mem_testFunction_zeroReductive hR hk hkc
  let f : TestFunction R 1 := ⟨_,R.extendTestFunction_mem_testFunction hR 1 continuous_const hf⟩
  have hres (g : R.zeroGroup) : f.val g = (k g : ℂ) :=
    congrFun (R.extendTestFunction_restrict hR 1 (fun x => (k x : ℂ))) g
  have hfs : f ∈ sliceTests S := by
    change tsupport (fun g : R.zeroGroup => f.val g) ⊆ S
    apply Set.Subset.trans (closure_mono ?_) hks
    intro g hg he
    exact hg (by change f.val g = 0; rw [hres,show k g = 0 from he,Complex.ofReal_zero])
  have hi := (locallyIntegrable_iff_tests hR b).mp hb f
  have hi' := integrable_sliceTest (μ := μ) hc hfs
  have ht := he f hfs
  unfold slicePairing at ht
  simp only [hres] at hi hi' ht
  simp only [Complex.real_smul,Pi.sub_apply,mul_sub,integral_sub hi hi',ht,sub_self]

theorem exists_sliceTest_ne_zero (hR : R.IsInnerType) (hS : IsOpen S) (hc : ContinuousOn c S)
    (hn : ¬ c =ᵐ[μ.restrict S] 0) : ∃ f ∈ sliceTests S, slicePairing μ c f ≠ 0 := by
  by_contra! he
  apply hn
  symm
  refine ae_eq_of_sliceTests hR hS hc (continuous_const.locallyIntegrable) fun f hf => ?_
  simp [he f hf,show slicePairing μ (0 : R.zeroGroup → ℂ) f = 0 by simp [slicePairing]]

omit [IsLocallyFiniteMeasure μ] in
theorem HasTraceRestriction.density (h : HasTraceRestriction X U S c) :
    HasSliceDensity μ (orientedTrace X U (-1)) := by
  obtain ⟨b,_,hb⟩ := h
  exact ⟨b,hb⟩

omit [IsLocallyFiniteMeasure μ] in
theorem HasTraceRestriction.on_sliceTests (h : HasTraceRestriction X U S c) (hS : IsOpen S)
    {f : TestFunction R 1} (hf : f ∈ sliceTests S) :
    orientedTrace X U (-1) f = slicePairing μ c f := by
  obtain ⟨b,hb,ht⟩ := h
  refine (ht f).2.trans (integral_congr_ae ?_)
  filter_upwards [(ae_restrict_iff' hS.measurableSet).mp hb] with g hg
  by_cases hs : g ∈ S
  · rw [hg hs]
  have h0 : f.val g = 0 := by
    by_contra h'
    exact hs (hf (subset_tsupport _ h'))
  rw [h0,zero_mul,zero_mul]

theorem hasTraceRestriction_iff_sliceTests (hR : R.IsInnerType) (hS : IsOpen S)
    (hc : ContinuousOn c S) : HasTraceRestriction X U S c ↔
      HasSliceDensity μ (orientedTrace X U (-1)) ∧
        ∀ f ∈ sliceTests S, orientedTrace X U (-1) f = slicePairing μ c f := by
  refine ⟨fun h => ⟨h.density,fun _ hf => h.on_sliceTests hS hf⟩,?_⟩
  rintro ⟨⟨b,hb⟩,he⟩
  exact ⟨b,ae_eq_of_sliceTests hR hS hc
    ((locallyIntegrable_iff_tests hR b).mpr fun f => (hb f).1)
    (fun f hf => (hb f).2.symm.trans (he f hf)),hb⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
