import Langlands.Stabilization.Ordinary.Spectral.InducingFibre
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Domination of height integrals for exponential twists of the inducing forms. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 200000

open Filter MeasureTheory Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical Topology TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.HeightLimit

section Convex

open Set

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace H] {μ : Measure H} {R : Set E}

/-- It is enough to have integrable majorants at the regular parameters.
The convex profile itself need not be measurable away from those parameters. -/
theorem uniform_majorant (g : E → H → ℝ)
    (hc : ∀ h, ConvexOn ℝ univ fun z => g z h)
    (hr : ∀ z ∈ R, ∃ b : H → ℝ, Integrable b μ ∧ ∀ᵐ h ∂μ, g z h ≤ b h)
    (hn : convexHull ℝ R ∈ 𝓝 (0 : E)) :
    ∃ b : H → ℝ, Integrable b μ ∧ ∀ᶠ z in 𝓝 (0 : E), ∀ᵐ h ∂μ, g z h ≤ b h := by
  let S := {z : E | ∃ b : H → ℝ, Integrable b μ ∧ ∀ᵐ h ∂μ, g z h ≤ b h}
  have hs : Convex ℝ S := by
    rintro x ⟨b,hb,hx⟩ y ⟨c,hc',hy⟩ a d ha hd had
    refine ⟨_,(hb.const_mul a).add (hc'.const_mul d),?_⟩
    filter_upwards [hx,hy] with h hx' hy'
    exact ((hc h).2 (mem_univ x) (mem_univ y) ha hd had).trans
      (add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hd))
  obtain ⟨p,hp,hsub⟩ := exists_mem_interior_convexHull_affineBasis hn
  have hv (i) : p i ∈ S := convexHull_min (show R ⊆ S from fun z hz => hr z hz) hs
    (hsub (subset_convexHull ℝ _ (mem_range_self i)))
  choose b hb hle using hv
  let B (h : H) := ∑ i, ‖b i h‖
  refine ⟨B,integrable_finsetSum _ (fun i _ => (hb i).norm),?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hp] with z hz
  filter_upwards [ae_all_iff.mpr hle] with h hh
  have hc' : Convex ℝ {w | g w h ≤ B h} := by simpa using (hc h).convex_le (B h)
  refine convexHull_min (fun w hw => ?_) hc' hz
  obtain ⟨i,rfl⟩ := hw
  exact (hh i).trans ((show b i h ≤ ‖b i h‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => norm_nonneg (b j h)) (Finset.mem_univ i)))

omit [FiniteDimensional ℝ E] in
theorem hull_near_zero (ho : IsOpen R) (hd : closure R ∈ 𝓝 (0 : E)) :
    convexHull ℝ R ∈ 𝓝 (0 : E) := by
  have hne : R.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    rw [h, closure_empty] at hd
    exact empty_notMem _ hd
  have h : (interior (convexHull ℝ R)).Nonempty :=
    hne.mono (interior_maximal (subset_convexHull ℝ R) ho)
  rw [← mem_interior_iff_mem_nhds,
    ← (convex_convexHull ℝ R).interior_closure_eq_interior_of_nonempty_interior h]
  exact interior_mono (closure_mono (subset_convexHull ℝ R)) (mem_interior_iff_mem_nhds.mpr hd)

end Convex

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    {C : CompoundBranch D M} (U : C.HeightLimit) (m : ∀ v, C.Q.Λ v)
    (χ : C.Q.H → C.Q.ι → (C.σ → ℂ) →ₗ[ℂ] ℂ)

/-- Exponential twisting at a fixed tuple of Levis, usually the inducing tuple. -/
def Twists : Prop :=
  ∀ v q, ∀ᵐ h ∂C.Q.μ, ∀ z ∈ C.regular,
    C.Q.I z v (C.Q.height h v) (m v) q = Complex.exp (χ h v z) * U.form h v (m v) q

variable {U m χ} (ht : U.Twists m χ)
include ht

theorem Twists.weak : U.WeakAt m := by
  intro v q
  filter_upwards [ht v q] with h hh
  have he : Continuous (fun z => Complex.exp (χ h v z) * U.form h v (m v) q) :=
    ((χ h v).continuous_of_finiteDimensional.cexp).mul continuous_const
  have hl := he.continuousWithinAt (s := C.regular) (x := 0)
  simp only [ContinuousWithinAt, map_zero, Complex.exp_zero, one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin, C.compare] with z hz hc
  exact (hh z hz).symm.trans (hc v (m v) _ q).symm

theorem Twists.tensor (q : ⨂[ℂ] v, (C.Q.D.localAt v (m v)).A.Q) :
    ∀ᵐ h ∂C.Q.μ, ∀ z ∈ C.regular,
      evaluate (fun v => C.Q.I z v (C.Q.height h v) (m v)) q =
        Complex.exp ((∑ v, χ h v) z) * evaluate (fun v => U.form h v (m v)) q := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    filter_upwards [eventually_all.mpr (fun v : C.Q.ι => ht v (f v))] with h hh
    intro z hz
    simp only [map_smul, smul_eq_mul, evaluate_pure, fun v => hh v z hz,
      LinearMap.sum_apply, Complex.exp_sum, Finset.prod_mul_distrib]
    exact mul_left_comm _ _ _
  | add q r hq hr =>
    filter_upwards [hq,hr] with h hq' hr'
    intro z hz
    rw [map_add, map_add, hq' z hz, hr' z hz, mul_add]

variable (g : C.Q.Γ) (f : L.Tests (C.T.index g)) (hm : C.Q.P.d g m ≠ 0)
include hm

theorem Twists.dominated (hn : convexHull ℝ C.regular ∈ 𝓝 (0 : C.σ → ℂ)) :
    Dominated C g f m := by
  let q := orbital C g f m
  let a (h : C.Q.H) := evaluate (fun v => U.form h v (m v)) q
  let r (z : C.σ → ℂ) (h : C.Q.H) := ‖Complex.exp ((∑ v, χ h v) z) * a h‖
  have he (z) (hz : z ∈ C.regular) : ∀ᵐ h ∂C.Q.μ, ‖integrand C g f m z h‖ = r z h := by
    filter_upwards [ht.tensor q] with h hh using congrArg norm (hh z hz)
  have hc (h) : ConvexOn ℝ Set.univ fun z => r z h := by
    let T := ∑ v, χ h v
    simp only [r, norm_mul, Complex.norm_exp, mul_comm _ ‖a h‖]
    change ConvexOn ℝ Set.univ (fun z => ‖a h‖ • Real.exp (Complex.reLm (T z)))
    simpa only [Function.comp_apply, Set.preimage_univ, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply] using
      (convexOn_exp.comp_linearMap (Complex.reLm.comp (T.restrictScalars ℝ))).smul (norm_nonneg (a h))
  obtain ⟨b,hb,hb'⟩ := uniform_majorant (μ := C.Q.μ) r hc (fun z hz =>
    ⟨_,((C.Q.integrable z hz g m hm).2 ((C.Q.B g).classOf (C.T.test g f))).norm,
      (he z hz).mono fun _ h => h.symm.le⟩) hn
  refine ⟨b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin, hb'.filter_mono nhdsWithin_le_nhds] with z hz hbz
  filter_upwards [he z hz,hbz] with h hh hle using hh.le.trans hle

theorem Twists.dominated_unitary
    (hu : ∀ z ∈ C.regular, ∀ᵐ h ∂C.Q.μ, ((∑ v, χ h v) z).re = 0) :
    Dominated C g f m := by
  have hne : C.regular.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he => by
    have h := C.near
    rw [he, closure_empty] at h
    exact h
  obtain ⟨w,hw⟩ := hne
  refine ⟨_,((C.Q.integrable w hw g m hm).2 ((C.Q.B g).classOf (C.T.test g f))).norm,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  filter_upwards [ht.tensor (orbital C g f m),hu z hz,hu w hw] with h hh hz' hw'
  change ‖integrand C g f m z h‖ ≤ ‖integrand C g f m w h‖
  simp only [integrand, hh z hz, hh w hw, norm_mul, Complex.norm_exp, hz', hw', le_refl]

end Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.HeightLimit

#check Langlands.Stabilization.Ordinary.Spectral.CompoundBranch.HeightLimit.Twists
