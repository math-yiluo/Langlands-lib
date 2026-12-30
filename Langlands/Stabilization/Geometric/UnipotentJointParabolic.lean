import Langlands.Stabilization.Geometric.UnipotentParabolicQuotients
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviBlockIwasawa

/-! # The parabolic quotient calculation for a joint infinite test -/

noncomputable section
open Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.QuotientIntegration MeasureTheory
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit.Parabolic

section Products

open Langlands.NormalizedIntertwining.Archimedean

variable {I : Type} [Fintype I] {X Y Z : I → Type}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Z i)]

private theorem pi_scale (m : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (m i)] (c : I → ℝ≥0) :
    Measure.pi (fun i => c i • m i) = (∏ i, c i) • Measure.pi m := by
  refine Measure.pi_eq (μ := fun i => c i • m i) fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi]
  change ((∏ i, c i : ℝ≥0) : ℝ≥0∞) * (∏ i, m i (s i)) =
    ∏ i, (c i : ℝ≥0∞) * m i (s i)
  rw [Finset.prod_mul_distrib, ENNReal.ofNNReal_finsetProd]

private theorem fibres (m : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (m i)]
    (d : I → ℝ≥0) (hd : ∀ i, 0 < d i) (S : ∀ i, Y i → Y i)
    (hS : ∀ i, MeasurePreserving (S i) (m i) ((d i)⁻¹ • m i))
    (t : (∀ i, Y i) → ℂ) (ht : Measurable t) :
    (∫ z, t z ∂Measure.pi m) =
      (∏ i, (d i : ℂ)) * ∫ z, t (fun i => S i (z i)) ∂Measure.pi m := by
  have h := measurePreserving_pi m (fun i => (d i)⁻¹ • m i) (f := S) hS
  rw [pi_scale] at h
  rw [← integral_map h.measurable.aemeasurable ht.aestronglyMeasurable, h.map_eq,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have hn : (∏ i, (d i : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast (hd i).ne'
  push_cast
  rw [Finset.prod_inv_distrib, mul_inv_cancel_left₀ hn]

private theorem slices (m : ∀ i, Measure (X i)) (n : ∀ i, Measure (Y i)) (l : ∀ i, Measure (Z i))
    [∀ i, SigmaFinite (m i)] [∀ i, SigmaFinite (n i)] [∀ i, SigmaFinite (l i)]
    (Q : ∀ i, X i × Y i → Z i) (hQ : ∀ i, MeasurePreserving (Q i) ((m i).prod (n i)) (l i))
    (f : (∀ i, Z i) → ℂ) (hf : Integrable f (Measure.pi l)) :
    (∫ z, f z ∂Measure.pi l) =
      ∫ x, ∫ y, f (fun i => Q i (x i,y i)) ∂Measure.pi n ∂Measure.pi m := by
  let R := fun z : (∀ i, X i) × (∀ i, Y i) => fun i => Q i (z.1 i,z.2 i)
  have h : MeasurePreserving R ((Measure.pi m).prod (Measure.pi n)) (Measure.pi l) :=
    (measurePreserving_pi _ _ (f := Q) hQ).comp
      ((measurePreserving_piProdEquiv m n).symm (piProdEquiv X Y))
  have hm : AEStronglyMeasurable f (((Measure.pi m).prod (Measure.pi n)).map R) :=
    h.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hm]
  exact integral_prod _ (h.integrable_comp_of_integrable hf)

end Products

open scoped CategoryTheory.MonObj
open Langlands.TraceFormula.Ordinary.RationalTest OrbitalLift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_secondCountable place_locallyCompact component_secondCountable
  sndU sndK lcU compactK pointMeasurable pointBorel
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {A C : InfiniteData F}
    {j : C.Label} {l : A.Label} (P : ∀ w, Parabolic (C w) (A w) (j w) (l w))

def jointConstant (f : A.Test) (y : C.Points j) : ℂ :=
  (∏ w, ((P w).root (y w) : ℂ)) *
    ∫ z, (f l).val (fun w => (P w).argument (y w) (z w))
      ∂Measure.pi (fun w => (P w).du.prod (P w).dk)

variable {c : ∀ w, (C w).OrbitalInputs} {a : ∀ w, (A w).OrbitalInputs}
    (hc : InfiniteData.Integrals c) (ha : InfiniteData.Integrals a)
    (p : C.Index) (r : A.Index)
    (B : ∀ w, Parabolic (C w) (A w) (p w).1 (r w).1)
    (H : ∀ w, (B w).Common (c w) (a w) (p w).2 (r w).2)
    {d : InfinitePlace F → ℝ≥0} (hd : ∀ w, (B w).Jacobian (p w).2 (d w))

include H hd in
theorem joint_classical (f : A.Test) (g : C.Test) (hf : Continuous (f (fun w => (r w).1)).val)
    (hg : ∀ y, (g (fun w => (p w).1)).val y = jointConstant B f y) :
    hc.classical p g = (∏ w, ((B w).root (p w).2.val : ℂ) * (d w : ℂ)) * ha.classical r f := by
  let m := fun w => (c w).measures.quotient (p w).1 (p w).2
  let n := fun w => (B w).du.prod (B w).dk
  let vol := fun w => (a w).measures.quotient (r w).1 (r w).2
  let Q := fun w => (H w).cosets
  let R := InfiniteData.restrictOrbit r f
  have hm : ∀ w, SigmaFinite (m w) := fun w => hc.sigmaFinite w (p w)
  have hv : ∀ w, SigmaFinite (vol w) := fun w => ha.sigmaFinite w (r w)
  have hn : ∀ w, SigmaFinite (n w) := fun w => inferInstance
  have he : ha.classical r f = ∫ x, ∫ z, R (fun w => Q w (x w,z w)) ∂Measure.pi n ∂Measure.pi m :=
    slices m n vol Q (fun w => (H w).preserving_cosets) R (ha.converges r f)
  rw [he,← integral_const_mul]
  change (∫ x, InfiniteData.restrictOrbit p g x ∂Measure.pi m) = _
  congr 1
  funext x
  let y := InfiniteData.point p x
  let T := fun z : ∀ w, (B w).Fibre => (f (fun w => (r w).1)).val
    (fun w => (B w).argument (y w) (z w))
  let S := fun w => (B w).shift (y w)
  have ht : Measurable T := by
    apply Continuous.measurable
    apply hf.comp
    apply continuous_pi
    intro w
    unfold argument
    fun_prop
  have hs (w) : MeasurePreserving (S w) (n w) ((d w)⁻¹ • n w) ∧
      (B w).root (y w) = (B w).root (p w).2.val := by
    let Y := fun q => ((C w).ordinary (p w).1).orbitFunction (p w).2.val id q
    change MeasurePreserving ((B w).shift (Y (x w))) _ _ ∧ (B w).root (Y (x w)) = _
    generalize x w = q
    induction q using Quotient.inductionOn with
    | h u =>
      have h := (B w).shift_measure (p w).2 (hd w) u
      rw [← ENNReal.coe_inv (hd w).1.ne'] at h
      exact ⟨h,((hd w).2 u).2⟩
  have eq (z : ∀ w, (B w).Fibre) : R (fun w => Q w (x w,z w)) = T (fun w => S w (z w)) := by
    apply congrArg (f (fun w => (r w).1)).val
    funext w
    let Y := fun q => ((C w).ordinary (p w).1).orbitFunction (p w).2.val id q
    change ((A w).ordinary (r w).1).orbitFunction (r w).2.val id (Q w (x w,z w)) =
      (B w).argument (Y (x w)) ((B w).shift (Y (x w)) (z w))
    generalize x w = q
    induction q using Quotient.inductionOn with | h u => exact (H w).cosets_eval u (z w)
  change (g (fun w => (p w).1)).val y = _
  rw [hg, jointConstant, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [eq, fun w => (hs w).2]
  exact congrArg (_ * ·) (fibres n d (fun w => (hd w).1) S (fun w => (hs w).1) T ht)

include H hd in
theorem joint_normalized (f : A.Test) (g : C.Test) (hf : Continuous (f (fun w => (r w).1)).val)
    (hg : ∀ y, (g (fun w => (p w).1)).val y = jointConstant B f y)
    (k : InfinitePlace F → ℂ)
    (hk : ∀ w, ((C w).weight (p w).1 (p w).2 : ℂ) *
      (((B w).root (p w).2.val : ℂ) * (d w : ℂ)) =
        k w * ((A w).weight (r w).1 (r w).2 : ℂ)) :
    hc.orbital p g = (∏ w, k w) * ha.orbital r f := by
  change InfiniteData.weight p * hc.classical p g =
    (∏ w, k w) * (InfiniteData.weight r * ha.classical r f)
  rw [joint_classical hc ha p r B H hd f g hf hg,← mul_assoc,← mul_assoc]
  unfold InfiniteData.weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congrArg (· * ha.classical r f) (Finset.prod_congr rfl fun w _ => hk w)

end Langlands.Stabilization.Geometric.RegularOrbit.Parabolic
