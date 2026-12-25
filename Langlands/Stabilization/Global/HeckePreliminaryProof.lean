import Langlands.Stabilization.Global.HeckePreliminary

/-! # Proof of the preliminary comparison on the simple endoscopic groups -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u i w v k

/-- At every nonnegative radius the ambient class parts and the stable classes of the
simple family satisfy the comparison on all compatible families. Off the simultaneous
parameter image the ambient component vanishes, the nonsimple stable terms vanish on
symmetric tests, each simple stage satisfies the reduction, and the weighted discrete
traces sum to zero on every compatible family. Under the character inputs, every
simple stage is supported on symmetric tests and exhaustive. -/
theorem heckePreliminary : HeckePreliminaryStatement.{u,i,w,v,k} := by
  intro PL F _ _ K _ _ _ A N Z _ _ E W _ _ L a B P C' J R D hR
  -- The analytic data of the ambient trace formula, as local instances.
  let _ := D.normed
  let _ := D.inner
  let _ := D.finiteDim
  let _ := D.measurable
  let _ := D.borel
  let _ := D.finite
  let _ := D.regular
  -- Lower-degree support at the ambient parameter.
  have hInd := PL.induction PL.blocks P R hR D.separates
  -- The comparison on all compatible families at each nonnegative radius.
  have hFam : ∀ t, 0 ≤ t → B.FamilyIdentity J.datum J.ell J.σ id (D.C t) (C' t) :=
    fun t ht =>
      (PL.families PL.levels PL.projection B J.datum J.ell J.σ D.stabilization.admissible
        D.symmetric).2.2.2.2 id (D.C t) (C' t) (fun e => (D.expansions.stable t ht e).stable)
        (D.comparison.classes t ht)
  -- The ambient component vanishes off the simultaneous image.
  have hAmb : ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c → Z.component id (D.C t) c = 0 :=
    fun t ht =>
      (PL.ambient PL.fixed PL.joint PL.levels P D.M D.H t (D.I t) (D.U t) (D.C t) D.classifies
        (D.stabilization.trace t ht) (D.expansions.trace t ht) (D.linear t ht)).2.2.2
  -- The reduction on each simple stage.
  have hRed : ∀ t (ht : 0 ≤ t) c, ¬ P.Occurs t c → ∀ e : J.simple, (J.stage e).Reduced t c :=
    fun t ht c hc e =>
      (((PL.reduction PL.blocks PL.induction PL.levels PL.descent PL.term PL.sum PL.fixed
        PL.joint PL.ordinary PL.discrete PL.split (J.stage e) R t (D.proper t ht e)).2 hR
        D.separates c hc).2.2 (D.spectral t ht e)).2
  have hOff : ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c → J.OffImage t c := by
    intro t ht c hc
    -- A nonzero nonsimple term would give a lower-degree product source.
    have products : ∀ e, e ∉ J.simple → ∀ f : (B.Y e).D.space,
        f.val ∈ (B.Y e).D.symmetric (J.σ e) →
        (B.Y e).component (B.M e).T.transfer.val (C' t e) c f = 0 := by
      intro e he f hf
      by_contra hne
      exact ((hInd.2 t c).2.2 hc).1 (D.product t ht c e he f hf hne)
    have reduction := hRed t ht c hc
    -- Each weighted stable term is the weighted discrete trace, or zero off the simple data.
    have weighted : ∀ (Y : J.system.Fam) e,
        B.iota e * (B.Y e).component (B.M e).T.transfer.val (C' t e) c
          (B.representatives J.datum J.ell J.σ Y e) = J.traced t c e Y := by
      intro Y e
      have hsym : (B.representatives J.datum J.ell J.σ Y e).val ∈
          (B.Y e).D.symmetric (J.σ e) := (Y.val e).property
      by_cases h : e ∈ J.simple
      · have hr := reduction ⟨e, h⟩
        rw [HeckeSystem.SimpleFamily.traced, dite_eq_left h]
        exact congrArg (B.iota e * ·) ((hr.stable _ hsym).symm.trans (hr.trace _).2)
      · rw [HeckeSystem.SimpleFamily.traced, dite_eq_right h, products e h _ hsym, mul_zero]
    -- Evaluate the family identity at `c`, where the ambient side vanishes.
    have vanishing : ∀ Y : J.system.Fam, HasSum (fun e => J.traced t c e Y) 0 := by
      intro Y
      obtain ⟨f, hf⟩ := Y.property.2
      have hid := congrArg (fun z => z c) (hFam t ht f Y hf)
      have h0 : Finsupp.mapDomain id (D.C t f) c = 0 := LinearMap.congr_fun (hAmb t ht c hc) f
      simp only [h0, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hid
      have hsum : ∑ e ∈ B.support J.datum J.ell J.σ Y, J.traced t c e Y = 0 :=
        Eq.trans (Finset.sum_congr rfl fun e _ => (weighted Y e).symm) hid.symm
      rw [← hsum]
      refine hasSum_sum_of_ne_finset_zero fun e he => ?_
      have hY : Y.val e = 0 := by
        by_contra hne
        exact he ((Set.Finite.mem_toFinset _).2 hne)
      have hrep : B.representatives J.datum J.ell J.σ Y e = 0 := by
        apply Subtype.ext
        change (Y.val e).val = 0
        rw [hY]
        rfl
      rw [← weighted Y e, hrep, map_zero, mul_zero]
    exact ⟨products, reduction, weighted, vanishing⟩
  refine ⟨fun t ht => ⟨hFam t ht, fun c hc => ⟨hAmb t ht c hc, hOff t ht c hc⟩⟩, ?_⟩
  -- Under the character inputs, the weighted character argument empties each fibre.
  intro hCI e
  have key : ∀ t (ht : 0 ≤ t) c, ¬ P.Occurs t c → J.fibre t c e = ∅ ∧
      ∀ f, operatorTrace ((J.stage e).D.operator (B.M e.val).T.transfer.val t c f) = 0 := by
    intro t ht c hc
    obtain ⟨hfin, hbd, hiso⟩ := hCI t ht c hc
    have htr : J.Traceable t c := fun e f => (D.spectral t ht e).traceClass c f
    obtain ⟨hM, hall⟩ := PL.weights PL.multiplicity PL.leading PL.positive J t c htr
    obtain ⟨M⟩ := hM
    exact (hall M).2.2.2 hbd hfin (hiso M) (fun Y => ((hOff t ht c hc).vanishing Y).tsum_eq) e
  -- Support follows from the two equalities of the reduction.
  refine ⟨fun t ht c hc f hf => ?_, fun t ht c hc => (key t ht c hc).1⟩
  have hr := hRed t ht c hc e
  have h1 : (J.stage e).X.component (J.stage e).T.transfer.val ((J.stage e).invariant t) c f = 0 :=
    ((hr.trace f).2).trans ((key t ht c hc).2 f)
  exact ⟨h1, (hr.stable f hf).symm.trans h1⟩

end Langlands.Stabilization.Global
