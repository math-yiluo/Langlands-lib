import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.CompactFiniteTwistedTraceProof
import Langlands.Representation.RealReductive.SwappedLefschetzTraceStatement
import Langlands.Representation.RealReductive.TensoringProjectedTrace

/-! # Proof of vanishing on exchanged Harish-Chandra summands -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.TraceFormula.IsotypicTrace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

private theorem trace_eq_zero_of_exchanges {E : Type w} [AddCommGroup E] [Module ℂ E]
    (U W : Submodule ℂ E) (hUW : IsCompl U W) (D : finiteRankEnd E)
    (hDU : U.map D.val ≤ W) (hDW : W.map D.val ≤ U) :
    FiniteRankEnd.trace D = 0 := by
  let e := U.prodEquivOfIsCompl W hUW
  let J := e.symm ≪≫ₗ (LinearEquiv.refl ℂ U).prodCongr (LinearEquiv.neg ℂ (M := W)) ≪≫ₗ e
  have hU (x : U) : J x.val = x.val := by
    change e ((LinearEquiv.refl ℂ U).prodCongr (LinearEquiv.neg ℂ (M := W)) (e.symm x.val)) =
      x.val
    rw [show e.symm x.val = (x, 0) from Submodule.prodEquivOfIsCompl_symm_apply_left U W hUW x]
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  have hW (y : W) : J y.val = -y.val := by
    change e ((LinearEquiv.refl ℂ U).prodCongr (LinearEquiv.neg ℂ (M := W)) (e.symm y.val)) =
      -y.val
    rw [show e.symm y.val = (0, y) from Submodule.prodEquivOfIsCompl_symm_apply_right U W hUW y]
    simp [e, Submodule.coe_prodEquivOfIsCompl']
  have hJ (z : E) : J (D.val z) = -(D.val (J z)) := by
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
    change J (D.val (x.val + y.val)) = -(D.val (J (x.val + y.val)))
    have hx : D.val x.val ∈ W := hDU ⟨x.val, x.property, rfl⟩
    have hy : D.val y.val ∈ U := hDW ⟨y.val, y.property, rfl⟩
    rw [map_add D.val, map_add J, hW ⟨_, hx⟩, hU ⟨_, hy⟩, map_add J, hU x, hW y]
    simpa only [map_add, map_neg, neg_add_rev, neg_neg] using
      add_comm (-(D.val x.val)) (D.val y.val)
  have hconj : FiniteRankEnd.conjugate J D = -D := by
    apply Subtype.ext
    ext z
    change J (D.val (J.symm z)) = -(D.val z)
    rw [hJ, J.apply_symm_apply]
  have htrace := FiniteRankEnd.trace_conjugate J D
  rw [hconj, map_neg] at htrace
  exact CharZero.neg_eq_self_iff.mp htrace

theorem swappedLefschetzTrace : SwappedLefschetzTraceStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R V ρ dπ hadm hHC U W hU hW hUW B I hI hIU hIW
    H hKH _ _ μ _ _ f hf hfc hfg
  obtain ⟨T, hT, hFinite, hRange⟩ :=
    compactFiniteIntegratedOperator V R.maximalCompact H hKH hadm μ f hf hfc hfg
  let HC := harishChandraSpace R V.toFrechet
  have hRangeHC : T.toLinearMap.range ≤ HC := by
    change T.toLinearMap.range ≤ harishChandraSpace R V.toFrechet
    rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm]
    exact hRange
  let A := harishChandraOperator V T hRangeHC
  have hA (P : Submodule ℂ HC) (hP : IsGKSubmodule ρ dπ P) : P.map A ≤ P := by
    rintro _ ⟨x, hx, rfl⟩
    let C := (P.map HC.subtype).topologicalClosure
    have hxC : x.val ∈ C := Submodule.le_topologicalClosure _ ⟨x, hx, rfl⟩
    have hTC : T x.val ∈ C := by
      rw [(hT x.val).2]
      exact Langlands.Analysis.NormalizedAverage.integral_mem_of_isClosed (E := V.Space) C
        (Submodule.isClosed_topologicalClosure (P.map HC.subtype : Submodule ℂ V.Space))
        (hT x.val).1
        (fun h => C.smul_mem (f h)
          (topologicalClosure_map_invariant hadm hHC P hP.1 hP.2 h x.val hxC))
    have hrecover : C.comap HC.subtype = P :=
      topologicalClosure_map_comap_eq hadm hHC P hP.1
    rw [← hrecover]
    exact hTC
  let C : T.toLinearMap.range →ₗ[ℂ] HC :=
    (T.toLinearMap.range.subtype).codRestrict HC (fun x => hRangeHC x.property)
  let S := C.range
  have hS : FiniteDimensional ℂ S := LinearMap.finiteDimensional_range C
  have hAS (x : HC) : A (I x) ∈ S :=
    ⟨⟨T (I x).val, ⟨(I x).val, rfl⟩⟩, rfl⟩
  have hDS : (A.comp I).range ≤ S := by
    rintro _ ⟨x, rfl⟩
    exact hAS x
  let D : finiteRankEnd HC := ⟨A.comp I,
    (mem_finiteRankEnd_iff _).2 (Submodule.finiteDimensional_of_le hDS)⟩
  have hDU : U.map D.val ≤ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hA W hW ⟨I x, hIU ⟨x, hx, rfl⟩, rfl⟩
  have hDW : W.map D.val ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hA U hU ⟨I x, hIW ⟨x, hx, rfl⟩, rfl⟩
  have : CompleteSpace T.toLinearMap.range := FiniteDimensional.complete ℂ _
  have hClass : IsTraceClass (T.comp B) :=
    (operatorTrace_finite_compression T.toLinearMap.range.subtypeL (T.rangeRestrict.comp B)).1
  refine ⟨T.comp B, hClass, ?_, fun x => hT (B x)⟩
  have htrace : operatorTrace (T.comp B) = FiniteRankEnd.trace D := by
    have hD : D.val.range ≤ S := hDS
    rw [FiniteRankEnd.trace_eq_subspace D S hD]
    apply operatorTrace_eq_trace_of_range (T.comp B) hClass HC.subtype
      HC.subtype_injective S (FiniteRankEnd.onSubspace D.val S hD)
    · intro x
      exact ⟨C ⟨T (B x), ⟨B x, rfl⟩⟩, ⟨_, rfl⟩, rfl⟩
    · intro x
      change T (B x.val.val) = T (I x.val).val
      rw [hI]
  rw [htrace, trace_eq_zero_of_exchanges U W hUW D hDU hDW]

end Langlands.RealReductive
