import Langlands.Stabilization.Ordinary.Spectral.ClassDisintegration
import Langlands.Analysis.WeightedProductIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockIwasawa

/-! Products of local orbital integration formulas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open MeasureTheory Filter Langlands.Analysis Langlands.NormalizedIntertwining.Archimedean
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped NNReal Classical CompactlySupported TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

/-- A local change of variables with a nonnegative Jacobian. The base measure
can already include factors depending only on the orbit. -/
structure OrbitalCoordinates {X Z R : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace R]
    (μ : Measure X) (p : C(X, Z)) (ν : Measure R) (label : R → Z) where
  Y : Type*
  [meas : MeasurableSpace Y]
  dy : Measure Y
  [finite : SigmaFinite dy]
  point : R × Y → X
  jac : R × Y → ℝ≥0
  point_meas : Measurable point
  jac_meas : Measurable jac
  push : ((ν.prod dy).withDensity (fun z => jac z)).map point = μ
  parameter : ∀ᵐ z ∂ν.prod dy, p (point z) = label z.1

attribute [instance] OrbitalCoordinates.meas OrbitalCoordinates.finite

namespace OrbitalCoordinates

variable {X Z R : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Z]
    [MeasurableSpace R] {μ : Measure X} {p : C(X, Z)} {ν : Measure R} {label : R → Z}

def value (C : OrbitalCoordinates μ p ν label) (f : C_c(X, ℂ)) (r : R) : ℂ :=
  ∫ y, C.jac (r,y) • f (C.point (r,y)) ∂C.dy

section Product

variable {W V : Type*} [Fintype W] {H : W → Type*} [∀ w, TopologicalSpace (H w)]
    [∀ w, MeasurableSpace (H w)] [∀ w, BorelSpace (H w)] [∀ w, SecondCountableTopology (H w)]
    {B : V → Type*} [∀ v, TopologicalSpace (B v)]
    {S : W → Type*} [∀ w, MeasurableSpace (S w)]
    {e : W ≃ V} {dx : ∀ w, Measure (H w)} [∀ w, SigmaFinite (dx w)]
    [∀ w, IsFiniteMeasureOnCompacts (dx w)] {p : ∀ w, C(H w, B (e w))}
    {ν : ∀ w, Measure (S w)} [∀ w, SigmaFinite (ν w)] {label : ∀ w, S w → B (e w)}
    (C : ∀ w, OrbitalCoordinates (dx w) (p w) (ν w) (label w))

private theorem formula (f : C_c(∀ w, H w, ℂ)) :
    let M := Measure.pi fun w => (ν w).prod (C w).dy
    let F := fun z : ∀ w, S w × (C w).Y =>
      (∏ w, (C w).jac (z w)) • f (fun w => (C w).point (z w))
    Integrable F M ∧ (∫ z, F z ∂M) = ∫ x, f x ∂Measure.pi dx := by
  have he : weightedCoordinateMeasure (fun w => (ν w).prod (C w).dy) (fun _ => Set.univ)
      (fun w => (C w).jac) (fun w => (C w).point) = dx := by
    funext w
    rw [weightedCoordinateMeasure,Measure.restrict_univ,(C w).push]
  have h := weightedProductIntegral (fun w => (ν w).prod (C w).dy) (fun _ => Set.univ)
    (fun w => (C w).jac) (fun w => (C w).point) f (fun _ => inferInstance)
    (by rw [he]; infer_instance) (fun w => (C w).jac_meas) (fun w => (C w).point_meas)
    f.continuous.stronglyMeasurable
  rw [he,Set.pi_univ,IntegrableOn,Measure.restrict_univ] at h
  exact ⟨h.2.mp (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport),h.1.symm⟩

/-- The joint chart for all compactly supported continuous tests, including
those that do not split across places. -/
def product : ClassChart (Measure.pi dx) (leftParameter e p) (Measure.pi ν)
    (fun r w => label w (r w)) where
  Y := ∀ w, (C w).Y
  dy := Measure.pi fun w => (C w).dy
  point z w := (C w).point (z.1 w,z.2 w)
  weight z := ((∏ w, (C w).jac (z.1 w,z.2 w) : ℝ≥0) : ℝ)
  parameter := by
    have h := (measurePreserving_piProdEquiv ν (fun w => (C w).dy)).symm
    have ha := Filter.eventually_all.mpr fun w =>
      (Measure.quasiMeasurePreserving_eval (fun w => (ν w).prod (C w).dy) w).ae (C w).parameter
    filter_upwards [h.quasiMeasurePreserving.ae ha] with z hz
    exact funext hz
  formula := by
    intro f
    have h := (measurePreserving_piProdEquiv ν (fun w => (C w).dy)).symm
    let F := fun z : ∀ w, S w × (C w).Y =>
      (∏ w, (C w).jac (z w)) • f (fun w => (C w).point (z w))
    have hi := formula C f
    have ha := h.integrable_comp_of_integrable (g := F) hi.1
    have hb := (h.integral_comp' F).trans hi.2
    have he (x : (∀ w, S w) × (∀ w, (C w).Y)) (w : W) :
        (piProdEquiv S (fun w => (C w).Y)).symm x w = (x.1 w,x.2 w) := rfl
    simpa only [F,Function.comp_def,he,NNReal.smul_def,Complex.real_smul] using And.intro ha hb

theorem value_product (f : ∀ w, C_c(H w, ℂ)) (r : ∀ w, S w) :
    (product C).value (pureTest f) r = ∏ w, (C w).value (f w) (r w) := by
  let F := fun w y => (C w).jac (r w,y) • f w ((C w).point (r w,y))
  refine Eq.trans ?_ (integral_fintype_prod_eq_prod F (μ := fun w => (C w).dy))
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change (((∏ w, (C w).jac (r w,y w) : ℝ≥0) : ℝ) : ℂ) *
      (∏ w, f w ((C w).point (r w,y w))) = ∏ w, F w (y w)
    simp only [F,NNReal.smul_def,Complex.real_smul,Finset.prod_mul_distrib,
      NNReal.coe_prod,Complex.ofReal_prod]

variable {A : W → Langlands.Endoscopy.SimultaneousTransfer.Tests}
    (t : ∀ w, (A w).Q →ₗ[ℂ] C_c(H w, ℂ))
    (orbit : ∀ w, S w → (A w).Index) (s : ∀ w, S w → ℂ)

theorem pure_orbital
    (hl : ∀ w (x : (A w).Q), ∀ᵐ r ∂ν w,
      (C w).value (t w x) r = s w r * (A w).eval (orbit w r) x)
    (x : ∀ w, (A w).Q) :
    ∀ᵐ r ∂Measure.pi ν, (product C).value (pureTest fun w => t w (x w)) r =
      (∏ w, s w (r w)) * ∏ w, (A w).eval (orbit w (r w)) (x w) := by
  have ha := Filter.eventually_all.mpr fun w =>
    (Measure.quasiMeasurePreserving_eval ν w).ae (hl w (x w))
  filter_upwards [ha] with r hr
  rw [value_product,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => hr w

/-- Local orbital normalizations on the input side suffice for the common
class weight comparison. The output chart may mix all places. -/
theorem classMatch [Fintype V] {I : Type*} [Fintype I]
    {Y : V → Type*} [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    (q : ⨂[ℂ] w, (A w).Q) (dy : ∀ v, Measure (Y v)) (f : C_c(∀ v, Y v, ℂ))
    (d : I → ℂ) (P : I → ∀ v, C(Y v, B v))
    (T : ∀ i, ClassChart (Measure.pi dy) (rightParameter e P i) (Measure.pi ν)
      (fun r w => label w (r w)))
    (hl : ∀ w (x : (A w).Q), ∀ᵐ r ∂ν w,
      (C w).value (t w x) r = s w r * (A w).eval (orbit w r) x)
    (hr : ∀ᵐ r ∂Measure.pi ν, (∏ w, s w (r w)) *
      evaluate (fun w => (A w).eval (orbit w (r w))) q = ∑ i, d i * (T i).value f r) :
    ClassMatch e q dx p t dy f d P :=
  ClassMatch.of_orbital e q dx p t dy f d P (product C) T
    (fun w r => orbit w (r w)) (fun r => ∏ w, s w (r w)) (pure_orbital C t orbit s hl) hr

end Product
end OrbitalCoordinates

end Langlands.Stabilization.Ordinary.Spectral.SliceLimits

#check Langlands.Stabilization.Ordinary.Spectral.SliceLimits.OrbitalCoordinates
