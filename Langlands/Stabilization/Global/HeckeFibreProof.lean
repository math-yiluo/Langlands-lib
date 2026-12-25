import Langlands.Stabilization.Global.HeckeFibre

/-! # Proof of the main trace across admissible levels in the ordinary comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral
universe u w i v

set_option maxHeartbeats 600000 in
/-- The global discrete trace of the parameter fibre serves at every admissible
level, and the invariant contribution differs from it by the proper remainder. -/
theorem heckeFibre : HeckeFibreStatement.{u,w,i,v} := by
  intro cor levels desc term hsum comp split rad joint ord disc partition mult
    F _ _ K _ _ _ U N Z P X _ _ E B I R L stab A _ _ _ _ _ _ κ H _ _ ho D norms characters full
    d hs count
  obtain ⟨nonneg, _, specialize⟩ := cor levels desc term hsum comp P
  obtain ⟨C, R', C', expansions, allTransfers⟩ := specialize X B I R L stab
  refine ⟨C, R', C', expansions, ?_⟩
  intro ξ q
  have spec := allTransfers ξ
  refine ⟨spec, ?_⟩
  intro ψ t c
  have ht : 0 ≤ t := nonneg ψ
  have cover := ((partition X D norms characters full).2 q).cover t c
  have tc := D.operator_traceClass count q t c
  obtain ⟨uniq, atLevels⟩ := disc levels X D q t c cover tc
  obtain ⟨M, trace, unique⟩ := uniq
  -- At a level where the spectral formula holds, the ordinary clause of the
  -- splitting statement gives a trace with the local comparison; by uniqueness
  -- it is the global trace `M`.
  have level : ∀ S (h : X.V ⊆ S), H.AtRadius (D.level S h) t (I t) →
      H.Comparison.{u,w,0,i} (D.level S h) q t c (C t) (fun f => M (includeLevel f)) := by
    intro S h atRadius
    obtain ⟨m, ⟨hm, _, comparison⟩, _⟩ :=
      (split rad joint ord levels disc X H S (D.level S h) t (I t) (R t) (C t)
        atRadius (stab.trace t ht) (expansions.trace t ht) q c).2 ho D rfl cover tc
    rw [unique m hm] at comparison
    exact comparison
  refine ⟨M, ⟨trace, (atLevels M).mp trace, ?_, ?_, ?_, ?_⟩, fun m hm => unique m hm.1⟩
  · intro a
    exact ⟨D.mult_pos count a.val, fun f => (((mult D q t c).2.1 f (tc f)).1 a).2.1,
      (mult D q t c).2.2 tc a⟩
  · intro f
    rw [(trace f).2]
    exact ((mult D q t c).2.1 f (tc f)).2
  · intro S h J T atRadius
    have cmp := level S h atRadius
    refine ⟨cmp, fun f => ⟨?_, fun g hmatch => ?_⟩⟩
    · have e : X.component q (C t) c (includeLevel f) = M (includeLevel f) + H.remainder J T f :=
        (cmp f).2.2.2.2.2.1
      change X.component q (C t) c (includeLevel f) - M (includeLevel f) = H.remainder J T f
      rw [e, add_sub_cancel_left]
    · exact (cmp f).2.2.2.2.2.2 B (C' t) (spec.classes t ht) g hmatch
  · intro hall
    refine LinearMap.ext fun f => ?_
    -- Put the test at an admissible level.
    obtain ⟨b, hb⟩ := f.property.2.2.2
    obtain ⟨S, hVS, hlev⟩ := (levels X.D X.U.K X.levels).2.1 b X.V
    let fS : X.Level S := ⟨f.val, (hlev S le_rfl).2 _ f.property hb⟩
    have hfS : includeLevel fS = f := rfl
    obtain ⟨atRadius, empty⟩ := hall S hVS
    have cmp := level S hVS atRadius fS
    rw [← hfS]
    change X.component q (C t) c (includeLevel fS) = M (includeLevel fS)
    rw [cmp.2.2.2.2.2.1, cmp.2.2.2.2.1 empty, add_zero]

end Langlands.Stabilization.Global
