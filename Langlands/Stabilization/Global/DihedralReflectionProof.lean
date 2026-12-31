import Langlands.Stabilization.Global.DihedralReflection
import Langlands.Stabilization.Global.DihedralClassProof
import Langlands.Stabilization.Global.HeckeSumProof
import Langlands.Stabilization.Global.JointTensorProof
import Langlands.Stabilization.Global.HeckeFamilyProductProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Coefficient.SL2CoefficientProof
import Langlands.Analysis.OperatorTraceProof

/-! # Recovery of the stable and torus terms from two invariant values -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Endoscopy.EllipticSL2 MeasureTheory
open Langlands.Endoscopy.EllipticSL2.RealSheets Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
open Coefficient HeckeSpectrum Dihedral
universe k z
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

namespace Dihedral.PacketTest
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  {S : Finset (FinitePlace F)} {f : X.Level S} (R : PacketTest.{k,z} X S f)

private theorem changeSums (v : R.places) (q : X.D.localTests R.σ v.val)
    (u : X.Level S) (hu : u.val = R.product.tensor (Function.update R.test v q))
    (hs : R.ExchangesSigns v q) :
    (R.replaceAt v q u hu).unsigned = R.unsigned ∧ (R.replaceAt v q u hu).signed = - R.signed := by
  obtain ⟨τ, hτ⟩ := hs
  let h := Function.update R.test v q
  have ht (b : R.label v) : R.localTrace v b (h v) = R.trace v (τ b) := by
    obtain ⟨E, hE⟩ := (hτ b).2
    have hid : E.symm.toContinuousLinearMap.comp E.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (R.rep v (τ b)).V := ContinuousLinearMap.ext fun x => E.symm_apply_apply x
    unfold h localTrace trace
    rw [Function.update_self, hE, (operatorTraceCyclicity _ _ _ _ _
      ((R.rep v (τ b)).traceClass (R.test v))).2.2, hid, ContinuousLinearMap.comp_id]
  have he (w : R.places) (hw : w ≠ v) (b : R.label w) :
      R.localTrace w b (h w) = R.trace w b := by
    unfold h
    rw [Function.update_of_ne hw]
    rfl
  constructor
  · change (∏ w, ∑ b, R.localTrace w b (h w)) = ∏ w, ∑ b, R.trace w b
    refine Finset.prod_congr rfl (fun w _ => ?_)
    by_cases hw : w = v
    · subst w
      simp only [ht]
      exact Equiv.sum_comp τ (R.trace v)
    · simp only [he w hw]
  · change (∏ w, ∑ b, R.sign w b * R.localTrace w b (h w)) =
        -(∏ w, ∑ b, R.sign w b * R.trace w b)
    have hv : (∑ b, R.sign v b * R.localTrace v b (h v)) =
        -(∑ b, R.sign v b * R.trace v b) := by
      rw [← Equiv.sum_comp τ (fun b => R.sign v b * R.trace v b), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [ht, (hτ b).1, neg_mul, neg_neg]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), hv, neg_mul]
    apply congrArg Neg.neg
    refine Eq.trans ?_ (Finset.mul_prod_erase _ _ (Finset.mem_univ v))
    refine congrArg (fun z => (∑ b, R.sign v b * R.trace v b) * z) (Finset.prod_congr rfl ?_)
    intro w hw
    simp only [he w (Finset.mem_erase.mp hw).1]

private theorem orbital {D : Type} (B : HeckeSystem X D) (e : D) (v : R.places)
    [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
    (dg : Measure (SL(2, ℝ))) [dg.IsHaarMeasure] {d : ℝ} [Fact (¬ IsSquare d)]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
    [dt.IsHaarMeasure] (a t : ℝˣ) (J : X.D.localTests R.σ v.val →ₗ[ℂ] groupTests)
    (hr : R.RealFactor B e v dg dt a t J) (q : X.D.localTests R.σ v.val)
    (hq : J q = realReflection (J (R.test v))) (u : X.Level S)
    (hu : u.val = R.product.tensor (Function.update R.test v q)) :
    X.stable (includeLevel f) = X.stable (includeLevel u) ∧
      (B.M e).orbital (includeLevel u) = -(B.M e).orbital (includeLevel f) := by
  obtain ⟨_, _, hst, L, hL⟩ := hr
  refine ⟨hst q u hu ?_, ?_⟩
  · rw [hq]
    exact sameRealRegularIntegrals_of_reflection dg (J (R.test v)) (add_comm _ _)
  · have hf : f.val = R.product.tensor (Function.update R.test v (R.test v)) := by
      rw [Function.update_eq_self, R.decomposes]
    rw [hL _ u hu, hL _ f hf, hq, realTransfer_reflection, map_neg]

end Dihedral.PacketTest

set_option maxHeartbeats 1200000 in
theorem dihedralReflection : DihedralReflectionStatement.{k,z} := by
  intro F _ _ X D B e c P I A T hadm hc ha ht S hS ho f R v _ _ dg _ d _ _ _ dt _ a t J hr q hq
  have hp : R.product.TwistPreserves := by
    intro x hx
    rw [P.ordinary]
    exact hx
  have hl := ((jointTensor heckeFamilyProduct placeTests R.infinity).2 R.product
    (Function.update R.test v q)).2 hp
  rw [R.level, R.finite] at hl
  let u : X.Level S := ⟨_, hl⟩
  obtain ⟨hs, hm⟩ := R.orbital B e v dg dt a t J hr q hq u rfl
  obtain ⟨g₀, hg⟩ := B.exists_levelMatching hadm hS f
  obtain ⟨g₁, hg'⟩ := B.exists_levelMatching hadm hS u
  let g : B.Tests := fun i => includeLevel (g₀ i)
  let g' : B.Tests := fun i => includeLevel (g₁ i)
  have hA := (ha _ _ hs).symm
  have hT : T e (g' e) = - T e (g e) := by
    rw [← map_neg]
    apply ht
    rw [map_neg]
    exact (hg' e).symm.trans (hm.trans (congrArg Neg.neg (hg e)))
  have onlyPair (l : B.Tests) : P.Only T S l := by
    refine ⟨ho.1, fun b hb h => ho.2.1 b h ⟨_, Finsupp.mem_support_iff.mp hb⟩, ?_⟩
    intro i hi hn b hb h
    exact (Finsupp.mem_support_iff.mp hb) (ho.2.2 i hi hn b h _)
  obtain ⟨hi, hx, _, hD, _⟩ := dihedralClass sl2Coefficient P I A T hc hS f g
    (fun i _ => hg i) (onlyPair g) R
  obtain ⟨_, hx', _, hD', _⟩ := dihedralClass sl2Coefficient P I A T hc hS u g'
    (fun i _ => hg' i) (onlyPair g') (R.replaceAt v q u rfl)
  rw [hA, hT, Finsupp.neg_apply, Finsupp.neg_apply] at hx'
  refine ⟨u, rfl, g, g', hg, hg', hA, hT, hi, ?_, ?_, fun h => ?_⟩
  · linear_combination -hx / 2 - hx' / 2
  · linear_combination 2 * hx' - 2 * hx
  · obtain ⟨hu, hd⟩ := R.changeSums v q u rfl h
    refine ⟨hu, hd, ?_⟩
    rw [hD, hD', hu, hd]
    constructor
    · rintro ⟨e₁,e₂⟩
      constructor
      · linear_combination (e₁ + e₂ - hx - hx') / 2
      · linear_combination 2 * (e₁ - e₂ - hx + hx')
    · rintro ⟨e₁,e₂⟩
      constructor
      · linear_combination hx + e₁ + e₂ / 4
      · linear_combination hx' + e₁ - e₂ / 4

end Langlands.Stabilization.Global
