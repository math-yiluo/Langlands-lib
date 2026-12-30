import Langlands.Endoscopy.Real.ProductRealRotationTraceDensity
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof

/-! # Recovering coset densities on the norm-one slice -/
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
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {Y : FullSigns hn φ C} {n : ℕ} {d : ℝˣ} {e : Chart d z} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ))
variable (U : F.RowLifts.{u,v,w} μ φ α) (ρ : RowExtensions.{u,v,w} F μ Y z) (a : ℤˣ)
  (f : TestFunction R 1)
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))

open scoped Classical

/-- Representative with sign one on the distinguished plane. -/
def signSection (r : RotationDual m) : PairSigns m := fun i => Option.elim i 1 (rotationDualEquiv m r)

theorem toRotationDual_signSection (r : RotationDual m) :
    toRotationDual m (signSection r) = r := by
  apply (rotationDualEquiv m).injective
  funext i
  exact div_one _

/-- Fourier coefficients on the oriented support, computed using the sign-one section. -/
def recoverTrace (e : Chart d z) (B : OrthogonalBlocks φ.toFull (Fin n))
    (ho : Nonempty (OrderedPresentation hn φ)) (V : PairSigns m → ℂ)
    (X : F.OrientedClasses.{u,v,w} μ φ) : ℂ :=
  (∑ r : RotationDual m, alternatingPairing e B ho X (supportComponent B ho r) *
    V (signSection r)) / (2 : ℂ)^m

include e B ho hs in
theorem recoverTrace_transform (b : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    recoverTrace e B ho (fun t => alternatingTransform e B ho b
      (supportComponent B ho (toRotationDual m t))) = b := by
  funext X
  have he := alternatingTransform_inversion (e := e) B ho hs b X
  rw [← finsum_comp_equiv (supportComponent B ho),finsum_eq_sum_of_fintype] at he
  simpa only [recoverTrace,toRotationDual_signSection] using he

variable (V : R.zeroGroup → PairSigns m → ℂ)

include e B ho hs in
theorem traceTransform_recoverTrace
    (h : ∀ t, TraceIntegral μ (fun g => f.val g * V g t) (traceTransform U ρ a f t))
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    TraceIntegral μ (fun g => f.val g * recoverTrace e B ho (V g) X)
      (orientedTrace X (U X) a⁻¹ f) := by
  let c (r : RotationDual m) := alternatingPairing e B ho X (supportComponent B ho r)
  let b (r : RotationDual m) (g : R.zeroGroup) := c r * (f.val g * V g (signSection r))
  have hi (r : RotationDual m) : Integrable (b r) μ := (h (signSection r)).1.const_mul _
  have he (g : R.zeroGroup) : f.val g * recoverTrace e B ho (V g) X =
      (∑ r, b r g) / (2 : ℂ)^m := by
    simp only [recoverTrace,← mul_div_assoc,Finset.mul_sum,b,c,mul_left_comm (f.val g)]
  simp only [TraceIntegral,he,div_eq_mul_inv]
  refine ⟨(integrable_finsetSum _ (fun r _ => hi r)).mul_const _,?_⟩
  rw [integral_mul_const, integral_finsetSum _ (fun r _ => hi r)]
  have hh (r : RotationDual m) : (∫ g, b r g ∂μ) = c r * traceTransform U ρ a f (signSection r) := by
    rw [(h (signSection r)).2,← integral_const_mul]
  simp only [hh,traceTransform_eq (e := e) B ho]
  exact (congrFun (recoverTrace_transform (e := e) B ho hs
    (fun Y => orientedTrace Y (U Y) a⁻¹ f)) X).symm.trans (div_eq_mul_inv _ _)

open scoped ContDiff Manifold
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Local integrability is equivalent to absolute convergence against each smooth test. -/
theorem locallyIntegrable_iff_tests (hR : R.IsInnerType) (b : R.zeroGroup → ℂ) :
    LocallyIntegrable b μ ↔ ∀ f : TestFunction R 1, Integrable (fun g : R.zeroGroup => f.val g * b g) μ := by
  constructor
  · intro h f
    have : T2Space G := R.t2Space
    let := R.expChartedSpace
    obtain ⟨hf,hc,_⟩ := (mem_testFunction R).mp f.property
    exact h.integrable_smul_left_of_hasCompactSupport (hf.continuous.comp continuous_subtype_val) hc
  · intro h
    exact locallyIntegrable_of_integrable_testFunction hR 1 continuous_const μ fun f hf => h ⟨f,hf⟩

/-- Equality on every smooth test determines a density up to null sets. -/
theorem ae_eq_of_traceIntegrals (hR : R.IsInnerType) {b b' : R.zeroGroup → ℂ}
    (T : TestFunction R 1 → ℂ)
    (h : ∀ f, TraceIntegral μ (fun g => f.val g * b g) (T f))
    (h' : ∀ f, TraceIntegral μ (fun g => f.val g * b' g) (T f)) : b =ᵐ[μ] b' := by
  let := (R.zeroReductive hR).expChartedSpace
  have : IsManifold 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) ∞ R.zeroGroup :=
    (R.zeroReductive hR).isManifold ∞
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hl := (locallyIntegrable_iff_tests (μ := μ) hR b).mpr fun f => (h f).1
  have hl' := (locallyIntegrable_iff_tests (μ := μ) hR b').mpr fun f => (h' f).1
  refine ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) hl hl'
    fun k hk hkc => ?_
  have hf := ofReal_mem_testFunction_zeroReductive hR hk hkc
  have hF := R.extendTestFunction_mem_testFunction hR 1 continuous_const hf
  have he := (h ⟨_,hF⟩).2.symm.trans (h' ⟨_,hF⟩).2
  have hres (g : R.zeroGroup) : R.extendTestFunction hR 1 (fun g => (k g : ℂ)) (g : G) = (k g : ℂ) :=
    congrFun (R.extendTestFunction_restrict hR 1 _) g
  simp only [hres] at he
  simpa only [Complex.real_smul] using he

include e B ho hs in
/-- Test all sign coordinates on the norm-one slice. The inverse coefficients must represent
individual traces, and the original densities must agree almost everywhere with their
reconstruction from these coefficients. -/
theorem traceTransform_represents_iff (hR : R.IsInnerType) :
    (∀ f : TestFunction R 1, ∀ t, TraceIntegral μ (fun g => f.val g * V g t)
      (traceTransform U ρ a f t)) ↔
    (∀ᵐ g ∂μ, ∀ t, V g t = alternatingTransform e B ho
      (recoverTrace.{u,v,w} (F := F) (μ := μ) e B ho (V g))
      (supportComponent B ho (toRotationDual m t))) ∧
    ∀ f : TestFunction R 1, ∀ X : F.OrientedClasses.{u,v,w} μ φ,
      TraceIntegral μ (fun g => f.val g * recoverTrace e B ho (V g) X)
        (orientedTrace X (U X) a⁻¹ f) := by
  let b (g : R.zeroGroup) : F.OrientedClasses.{u,v,w} μ φ → ℂ := recoverTrace e B ho (V g)
  let W (g : R.zeroGroup) (t : PairSigns m) := alternatingTransform e B ho (b g)
    (supportComponent B ho (toRotationDual m t))
  let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  have hw (f : TestFunction R 1) :
      (∀ t, TraceIntegral μ (fun g => f.val g * W g t) (traceTransform U ρ a f t)) ↔
      ∀ X, TraceIntegral μ (fun g => f.val g * b g X) (orientedTrace X (U X) a⁻¹ f) := by
    refine traceTransform_density_iff (e := e) B ho U ρ a f hs μ
      (fun g X => f.val g * b g X) (fun g t => f.val g * W g t) fun t => ?_
    filter_upwards with g
    simp only [W,alternatingTransform,finsum_eq_sum_of_fintype,Finset.mul_sum,
      mul_left_comm (f.val g)]
  constructor
  · intro h
    have hi := fun f => traceTransform_recoverTrace (e := e) B ho U ρ a f hs V (h f)
    refine ⟨ae_all_iff.mpr fun t => ?_,hi⟩
    exact ae_eq_of_traceIntegrals hR (fun f => traceTransform U ρ a f t)
      (fun f => h f t) (fun f => (hw f).mpr (hi f) t)
  · rintro ⟨hv,hi⟩ f t
    have he : (fun g : R.zeroGroup => f.val g * V g t) =ᵐ[μ] fun g => f.val g * W g t := by
      filter_upwards [hv] with g hg
      exact congrArg (f.val g * ·) (hg t)
    unfold TraceIntegral
    rw [integrable_congr he,integral_congr_ae he]
    exact (hw f).mpr (hi f) t

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
