import Langlands.Stabilization.Ordinary.Spectral.ClassWeights
import Langlands.TraceFormula.Ordinary.Products

/-! Passing from orbital values to the comparison of continuous class weights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open MeasureTheory Filter Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical CompactlySupported TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

variable {X Z R : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Z]
    [MeasurableSpace R]

/-- A weighted integration formula with the continuous parameter constant on
almost every fibre, up to a null set there. -/
structure ClassChart (μ : Measure X) (p : C(X, Z)) (ν : Measure R) (label : R → Z) where
  Y : Type*
  [meas : MeasurableSpace Y]
  dy : Measure Y
  [sfinite : SFinite dy]
  point : R × Y → X
  weight : R × Y → ℂ
  parameter : ∀ᵐ z ∂ν.prod dy, p (point z) = label z.1
  formula : ∀ f : C_c(X, ℂ), Integrable (fun z => weight z * f (point z)) (ν.prod dy) ∧
    (∫ z, weight z * f (point z) ∂ν.prod dy) = ∫ x, f x ∂μ

attribute [instance] ClassChart.meas ClassChart.sfinite

namespace ClassChart

variable {μ : Measure X} {p : C(X, Z)} {ν : Measure R} {label : R → Z}
    (C : ClassChart μ p ν label)

def value (f : C_c(X, ℂ)) (r : R) : ℂ :=
  ∫ y, C.weight (r,y) * f (C.point (r,y)) ∂C.dy

theorem evaluate_weight [SFinite ν] (f : C_c(X, ℂ)) (b : C(Z, ℂ)) :
    Integrable (fun r => C.value f r * b (label r)) ν ∧
    (∫ x, f x * b (p x) ∂μ) = ∫ r, C.value f r * b (label r) ∂ν := by
  let a : C_c(X, ℂ) := ⟨⟨fun x => f x * b (p x),
    f.continuous.mul (b.continuous.comp p.continuous)⟩,f.hasCompactSupport.mul_right⟩
  let F (z : R × C.Y) := C.weight z * f (C.point z) * b (label z.1)
  have he : (fun z => C.weight z * a (C.point z)) =ᵐ[ν.prod C.dy] F := by
    filter_upwards [C.parameter] with z hz
    change C.weight z * (f (C.point z) * b (p (C.point z))) = _
    rw [hz,← mul_assoc]
  have hi := (C.formula a).1.congr he
  have h (r : R) : (∫ y, F (r,y) ∂C.dy) = C.value f r * b (label r) :=
    integral_mul_const (b (label r)) (fun y => C.weight (r,y) * f (C.point (r,y)))
  constructor
  · exact hi.integral_prod_left.congr (ae_of_all _ h)
  · exact (C.formula a).2.symm.trans ((integral_congr_ae he).trans
      ((integral_prod F hi).trans (integral_congr_ae (ae_of_all _ h))))

end ClassChart

variable {W : Type*} [Fintype W] {H : W → Type*} [∀ w, TopologicalSpace (H w)]

def pureTest (f : ∀ w, C_c(H w, ℂ)) : C_c(∀ w, H w, ℂ) where
  toFun x := ∏ w, f w (x w)
  continuous_toFun := continuous_finsetProd _ fun w _ => (f w).continuous.comp (continuous_apply w)
  hasCompactSupport' := (isCompact_univ_pi (fun w => (f w).hasCompactSupport)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_piTensor_subset fun w => (f w : H w → ℂ))

omit [Fintype W] in
private theorem expansion {M : W → Type*} [∀ w, AddCommGroup (M w)] [∀ w, Module ℂ (M w)]
    (q : ⨂[ℂ] w, M w) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → ∀ w, M w), q = ∑ j, c j • PiTensorProduct.tprod ℂ (x j) := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod c x => exact ⟨1,fun _ => c,fun _ => x,by rw [Fin.sum_univ_one]⟩
  | add q r h k =>
    obtain ⟨m,c,x,hx⟩ := h
    obtain ⟨n,d,y,hy⟩ := k
    refine ⟨m+n,Fin.append c d,Fin.append x y,?_⟩
    rw [Fin.sum_univ_add,hx,hy]
    simp only [Fin.append_left,Fin.append_right]

section Orbital

variable {V I : Type*} [Fintype V] [Fintype I] [∀ w, MeasurableSpace (H w)]
    {A : W → Langlands.Endoscopy.SimultaneousTransfer.Tests}
    {B : V → Type*} [∀ v, TopologicalSpace (B v)]
    {Y : V → Type*} [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    (e : W ≃ V) (q : ⨂[ℂ] w, (A w).Q)
    (dx : ∀ w, Measure (H w)) (p : ∀ w, C(H w, B (e w))) (t : ∀ w, (A w).Q →ₗ[ℂ] C_c(H w, ℂ))
    (dy : ∀ v, Measure (Y v)) (f : C_c(∀ v, Y v, ℂ)) (d : I → ℂ) (P : I → ∀ v, C(Y v, B v))
    {ν : Measure R} {label : R → ∀ w, B (e w)}

/-- Record the two maps to the same tuple of class parameters. -/
def leftParameter : C(∀ w, H w, ∀ w, B (e w)) :=
  ⟨fun h w => p w (h w),continuous_pi fun w => (p w).continuous.comp (continuous_apply w)⟩

def rightParameter (i : I) : C(∀ v, Y v, ∀ w, B (e w)) :=
  ⟨fun y w => P i (e w) (y (e w)),continuous_pi fun w => (P i (e w)).continuous.comp
    (continuous_apply (e w))⟩

/-- The common scalar accounts for the normalization of the orbital values
relative to the measure on the base. -/
theorem ClassMatch.of_orbital [SFinite ν]
    (L : ClassChart (Measure.pi dx) (leftParameter e p) ν label)
    (T : ∀ i, ClassChart (Measure.pi dy) (rightParameter e P i) ν label)
    (orbit : ∀ w, R → (A w).Index) (s : R → ℂ)
    (hl : ∀ x : ∀ w, (A w).Q, ∀ᵐ r ∂ν,
      L.value (pureTest fun w => t w (x w)) r = s r * ∏ w, (A w).eval (orbit w r) (x w))
    (hr : ∀ᵐ r ∂ν, s r * evaluate (fun w => (A w).eval (orbit w r)) q =
      ∑ i, d i * (T i).value f r) : ClassMatch e q dx p t dy f d P := by
  obtain ⟨m,c,x,hq⟩ := expansion q
  refine ⟨m,c,x,hq,fun b => ?_⟩
  let a (j : Fin m) := pureTest fun w => t w (x j w)
  have hi (j) := L.evaluate_weight (a j) b
  have hk (i) := (T i).evaluate_weight f b
  refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (hi j).2) ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => congrArg (d i * ·) (hk i).2.symm)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (hi j).1.const_mul (c j)),
    ← integral_finsetSum _ (fun i _ => (hk i).1.const_mul (d i))]
  apply integral_congr_ae
  filter_upwards [hr,Filter.eventually_all.mpr (fun j => hl (x j))] with r h h'
  simp only [← mul_assoc,← Finset.sum_mul]
  rw [← h,hq,map_sum,Finset.mul_sum]
  simp only [a,h',map_smul,smul_eq_mul,evaluate_pure]
  exact congrArg (· * b (label r)) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

end Orbital
end Langlands.Stabilization.Ordinary.Spectral.SliceLimits

#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.ClassChart
