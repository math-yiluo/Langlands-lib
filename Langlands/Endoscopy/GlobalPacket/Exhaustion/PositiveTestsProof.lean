import Langlands.Endoscopy.GlobalPacket.Exhaustion.PositiveTests
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Convolution squares approximating local probability kernels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ComplexConjugate Topology Pointwise
open Langlands.Hecke Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

section Estimates

variable {A : Type} [Group A] [MeasurableSpace A] [MeasurableMul₂ A] [MeasurableInv A]
  {m : Measure A} [SFinite m] [m.IsMulLeftInvariant]

private def skew {𝕜 : Type} [Mul 𝕜] (f g : A → 𝕜) (z : A × A) := f z.1 * g (z.1⁻¹ * z.2)

private theorem skew_integrable {𝕜 : Type} [RCLike 𝕜] {f g : A → 𝕜}
    (hf : Integrable f m) (hg : Integrable g m) : Integrable (skew f g) (m.prod m) := by
  have h : MeasurePreserving (fun z : A × A => (z.1, z.1 * z.2)) (m.prod m) (m.prod m) :=
    measurePreserving_prod_mul m m
  rw [← h.integrable_comp_emb (MeasurableEquiv.shearMulRight A).measurableEmbedding]
  simpa only [Function.comp_def, skew, inv_mul_cancel_left] using hf.mul_prod hg

private theorem skew_mass (m : Measure A) [SFinite m] [m.IsMulLeftInvariant] (f g : A → ℝ) :
    (∫ z, skew f g z ∂m.prod m) = (∫ a, f a ∂m) * ∫ a, g a ∂m := by
  have h : MeasurePreserving (fun z : A × A => (z.1, z.1 * z.2)) (m.prod m) (m.prod m) :=
    measurePreserving_prod_mul m m
  rw [← h.integral_comp (MeasurableEquiv.shearMulRight A).measurableEmbedding]
  simpa only [skew, inv_mul_cancel_left] using (integral_prod_mul (μ := m) (ν := m) f g)

private theorem product_difference (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

private theorem convolution_difference {a b c d : A → ℂ}
    (ha : Integrable a m) (hb : Integrable b m) (hc : Integrable c m) (hd : Integrable d m) :
    (∫ x, ‖convolutionIntegral m a b x - convolutionIntegral m c d x‖ ∂m) ≤
      (∫ y, ‖a y - c y‖ ∂m) * (∫ y, ‖b y‖ ∂m) +
      (∫ y, ‖c y‖ ∂m) * (∫ y, ‖b y - d y‖ ∂m) := by
  have h := skew_integrable ha hb
  have k := skew_integrable hc hd
  have h₁ := skew_integrable (ha.sub hc).norm hb.norm
  have h₂ := skew_integrable hc.norm (hb.sub hd).norm
  calc
    _ ≤ ∫ z, ‖skew a b z - skew c d z‖ ∂m.prod m := by
      rw [integral_prod_symm (fun z => ‖skew a b z - skew c d z‖) (h.sub k).norm]
      refine integral_mono_ae (h.integral_prod_right.sub k.integral_prod_right).norm
        (h.sub k).integral_norm_prod_right ?_
      filter_upwards [h.prod_left_ae, k.prod_left_ae] with x hx kx
      change ‖(∫ y, skew a b (y, x) ∂m) - ∫ y, skew c d (y, x) ∂m‖ ≤ _
      rw [← integral_sub hx kx]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ z, skew (fun y => ‖a y - c y‖) (fun y => ‖b y‖) z +
        skew (fun y => ‖c y‖) (fun y => ‖b y - d y‖) z ∂m.prod m :=
      integral_mono (h.sub k).norm (h₁.add h₂) (fun z => product_difference _ _ _ _)
    _ = _ := by
      refine (integral_add h₁ h₂).trans ?_
      rw [skew_mass, skew_mass]
      rfl

variable [m.IsInvInvariant]

private theorem square_error {f : A → ℂ} {g : A → ℝ}
    (hf : Integrable f m) (hi : Integrable (fun y => conj (f y⁻¹)) m)
    (hg : Integrable g m) (hp : ∀ x, 0 ≤ g x) (hm : (∫ x, g x ∂m) = 1)
    {δ : ℝ} (hd : (∫ x, ‖f x - (g x : ℂ)‖ ∂m) < min 1 (δ / 3)) :
    (∫ x, ‖convolutionIntegral m (fun y => conj (f y⁻¹)) f x -
      ((∫ y, g y⁻¹ * g (y⁻¹ * x) ∂m : ℝ) : ℂ)‖ ∂m) < δ := by
  have hgi : Integrable (fun x => g x⁻¹) m :=
    (Measure.measurePreserving_inv m).integrable_comp_of_integrable hg
  have e (x : A) : ((∫ y, g y⁻¹ * g (y⁻¹ * x) ∂m : ℝ) : ℂ) =
      convolutionIntegral m (fun y => (g y⁻¹ : ℂ)) (fun y => (g y : ℂ)) x := by
    simp only [convolutionIntegral, ← integral_complex_ofReal, Complex.ofReal_mul]
  simp_rw [e]
  refine lt_of_le_of_lt (convolution_difference hi hf hgi.ofReal hg.ofReal) ?_
  have hnorm (x : A) : ‖(g x : ℂ)‖ = g x := by rw [Complex.norm_real, Real.norm_of_nonneg (hp x)]
  have he (x : A) : ‖conj (f x) - (g x : ℂ)‖ = ‖f x - (g x : ℂ)‖ := by
    rw [← Complex.norm_conj (f x - (g x : ℂ)), map_sub, Complex.conj_ofReal]
  simp_rw [he, hnorm]
  rw [integral_inv_eq_self (fun x => ‖f x - (g x : ℂ)‖) m, integral_inv_eq_self g m, hm, one_mul]
  have hb : (∫ x, ‖f x‖ ∂m) ≤ (∫ x, ‖f x - (g x : ℂ)‖ ∂m) + 1 := by
    rw [← hm]
    refine le_trans ?_ (integral_add (hf.sub hg.ofReal).norm hg).le
    apply integral_mono hf.norm ((hf.sub hg.ofReal).norm.add hg)
    intro x
    change ‖f x‖ ≤ ‖f x - (g x : ℂ)‖ + g x
    simpa only [sub_add_cancel, hnorm] using norm_add_le (f x - (g x : ℂ)) (g x : ℂ)
  have hn : 0 ≤ ∫ x, ‖f x - (g x : ℂ)‖ ∂m := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨h₀, hδ⟩ := lt_min_iff.mp hd
  have h₂ : (∫ x, ‖f x‖ ∂m) ≤ 2 := by linarith
  linarith [mul_le_mul_of_nonneg_left h₂ hn]

private theorem square_kernel {g : A → ℝ} {U V : Set A} (hV : V⁻¹ * V ⊆ U)
    (hg : Integrable g m) (hp : ∀ x, 0 ≤ g x) (hm : (∫ x, g x ∂m) = 1)
    (hs : Function.support g ⊆ V) :
    let k := fun x => ∫ y, g y⁻¹ * g (y⁻¹ * x) ∂m
    Integrable k m ∧ (∀ x, 0 ≤ k x) ∧ (∫ x, k x ∂m) = 1 ∧ Function.support k ⊆ U := by
  intro k
  have hgi : Integrable (fun x => g x⁻¹) m :=
    (Measure.measurePreserving_inv m).integrable_comp_of_integrable hg
  have h := skew_integrable hgi hg
  refine ⟨h.integral_prod_right, fun x => integral_nonneg (fun y => mul_nonneg (hp _) (hp _)), ?_, ?_⟩
  · exact (integral_prod_symm _ h).symm.trans ((skew_mass m _ _).trans (by
      rw [integral_inv_eq_self g m, hm, one_mul]))
  · intro x hx
    by_contra hn
    apply hx
    have he (y : A) : g y⁻¹ * g (y⁻¹ * x) = 0 := by
      by_contra hne
      obtain ⟨hy, hyx⟩ := mul_ne_zero_iff.mp hne
      exact hn (hV ⟨y, hs hy, y⁻¹ * x, hs hyx, mul_inv_cancel_left y x⟩)
    simp only [k, he, integral_zero]

end Estimates

private theorem small_open {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {U : Set A} (hu : IsOpen U) (h1 : 1 ∈ U) : ∃ V : Set A, IsOpen V ∧ 1 ∈ V ∧ V⁻¹ * V ⊆ U := by
  obtain ⟨V, hv, -, he, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset (hu.mem_nhds h1)
  refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hv, ?_⟩
  exact (Set.mul_subset_mul (show (interior V)⁻¹ ⊆ V by
    calc
      (interior V)⁻¹ ⊆ V⁻¹ := fun x h => show x⁻¹ ∈ V from interior_subset h
      _ = V := he) interior_subset).trans hm

open scoped CategoryTheory.MonObj

set_option maxHeartbeats 2600000 in
/-- Use common symmetric algebra witnesses on the full action and retain
only the level tests that are both allowed and positive. -/
theorem positiveTests : PositiveTestsStatement := by
  classical
  intro places slices finitePlaces levels products allowed kernels symm tests algebra
    F _ _ X _ _ D σ cover H
  let m : Measure (AdelicGroupPoints F X.G) := Measure.haar
  let : m.IsMulRightInvariant := adelicHaarUnimodularity.2 F X.G D.reductive
  let : m.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant m
  let J := {j : Σ S, X.Level S //
    (∃ h : X.V ⊆ j.1, AllowedTest (D.level j.1 h).twist.smooth X.D σ X.U.K j.1 j.2.val) ∧
    ∃ T : Lp ℂ 2 (canonicalMeasure F X.G) →L[ℂ] Lp ℂ 2 (canonicalMeasure F X.G),
      canonicalIntegratedAction F X.G D.reductive j.2.val (D.test (includeLevel j.2)) = star T * T}
  refine ⟨J, fun j => j.val.1, fun j => j.property.1.choose, fun j => j.val.2,
    fun j => j.property.1.choose_spec, ?_, fun j => j.property.2⟩
  intro S U ho h1 δ hδ
  obtain ⟨W, hw, hw1, hW⟩ := small_open ho h1
  have hs := (D.level X.V le_rfl).twist.smooth
  obtain ⟨-, -, near⟩ := symm levels kernels hs X.D D.central D.ordinary σ X.U.K X.levels cover H
  obtain ⟨j, -, g, hg, hp, hm, hgs, hd⟩ := near S W hw hw1 (min 1 (δ / 3)) (by positivity)
  let f : X.D.symmetric σ := ⟨j.2.val, j.2.property.2⟩
  obtain ⟨mul, inv⟩ := algebra levels kernels symm tests D (fun _ => ()) 0 () σ cover H
    (fun i : Empty => i.elim) (fun i => i.elim)
  obtain ⟨a, ha, hA, -⟩ := inv f
  obtain ⟨k, hk, hK, -⟩ := mul a f
  obtain ⟨V, hv⟩ := allowed places slices finitePlaces levels products D σ cover k
  let B := X.V ∪ (S ∪ V)
  have hb : X.V ⊆ B := Finset.subset_union_left
  have hsB : S ⊆ B := Finset.subset_union_left.trans Finset.subset_union_right
  have hvB : V ⊆ B := Finset.subset_union_right.trans Finset.subset_union_right
  have hall := hv B hvB (D.level B hb).twist.smooth
  let l : X.Level B := ⟨k.val, hall.1.1⟩
  have hpos := hK.trans (congrArg (· * canonicalIntegratedAction F X.G D.reductive f.val
    (D.test ⟨f.val, f.property.1⟩)) hA)
  let i : J := ⟨⟨B, l⟩, ⟨hb, hall⟩, _, hpos⟩
  obtain ⟨hi, hn, hu, hsu⟩ := square_kernel (m := m) hW hg hp hm hgs
  refine ⟨i, hsB, fun x => ∫ y, g y⁻¹ * g (y⁻¹ * x) ∂m, hi, hn, hu, hsu, ?_⟩
  change (∫ x, ‖k.val x - ((∫ y, g y⁻¹ * g (y⁻¹ * x) ∂m : ℝ) : ℂ)‖ ∂m) < δ
  have hf : Integrable f.val m := D.test ⟨f.val, f.property.1⟩
  have hi' : Integrable a.val m := D.test ⟨a.val, a.property.1⟩
  rw [ha] at hi'
  rw [hk, ha]
  exact square_error hf hi' hg hp hm hd

end Langlands.Endoscopy.GlobalPacket.Exhaustion
