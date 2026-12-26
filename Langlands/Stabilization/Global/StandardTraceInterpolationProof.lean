import Langlands.Stabilization.Global.StandardTraceInterpolation
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace
import Mathlib.Algebra.Module.Submodule.Union

/-! # Interpolation by finite-rank separation and triangular inversion -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.Ordinary.WeightedCharacter
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Stabilization.Global

universe i z y

variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {U : Submodule ℂ (H → ℂ)}

namespace TestCore

variable {D : TestIdeal U} {π : TestAction.{z} M U} (C : TestCore D π)

private def op : U →ₗ[ℂ] Module.End ℂ C.V :=
  (Algebra.lsmul ℂ ℂ C.V).toLinearMap.comp D.incl

private theorem range_le (f : U) (S : Submodule ℂ C.V)
    (h : ∀ x, π.act f x ∈ S.map C.emb) : (C.op f).range ≤ S := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨u,hu,he⟩ := h (C.emb v)
  have eq : u = C.op f v := C.injective (he.trans (C.intertwine f v))
  exact eq ▸ hu

private def rankOp (f : U) : finiteRankEnd C.V := by
  refine ⟨C.op f, (mem_finiteRankEnd_iff _).mpr ?_⟩
  obtain ⟨S,hS,h⟩ := C.finite f
  exact Submodule.finiteDimensional_of_le (C.range_le f S h)

private theorem trace_eq (f : U) :
    operatorTrace (π.act f) = FiniteRankEnd.trace (C.rankOp f) := by
  obtain ⟨S,hS,h⟩ := C.finite f
  rw [FiniteRankEnd.trace_eq_subspace (C.rankOp f) S (C.range_le f S h)]
  exact operatorTrace_eq_trace_of_range (π.act f) (π.traceClass f) C.emb C.injective S _ h
    (fun v => C.intertwine f v.val)

private theorem trace_translate (f g : U) (a : D.A) (hg : D.incl g = a * D.incl f) :
    operatorTrace (π.act g) = Spectral.translatedTrace (C.rankOp f) a := by
  rw [C.trace_eq g]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change D.incl g • v = a • D.incl f • v
  rw [hg, mul_smul]

end TestCore

namespace StandardTraces

variable {I : Type i} (A : StandardTraces.{i,z} M U I)

private theorem common : ∃ f : U, ∀ j, (A.core j).op f ≠ 0 := by
  have h (j : A.J) : LinearMap.ker (A.core j).op ≠ ⊤ := by
    obtain ⟨f,hf⟩ := (A.core j).active
    intro e
    apply hf
    exact LinearMap.mem_ker.mp (show f ∈ LinearMap.ker (A.core j).op by rw [e]; trivial)
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ h
  exact ⟨f, fun j hj => hf j (LinearMap.mem_ker.mpr hj)⟩

private theorem irreducible (sep : Spectral.FiniteRankSeparationStatement.{0,z,0})
    (c : A.J → ℂ) : ∃ f : U, ∀ j, operatorTrace ((A.π j).act f) = c j := by
  obtain ⟨f,hf⟩ := A.common
  obtain ⟨a,ha⟩ := sep A.ideal.A A.J (fun j => (A.core j).V) A.disjoint
    (fun j => ⟨A.ideal.incl f, hf j, ((A.core j).rankOp f).property⟩)
    (fun j => (A.core j).rankOp f) (fun j e => hf j (congrArg Subtype.val e)) c
  obtain ⟨g,hg⟩ := A.ideal.left a f
  exact ⟨g, fun j => ((A.core j).trace_translate f g a hg).trans (ha j)⟩

private theorem solve (c : (Σ b, (A.block b).Label) → ℂ)
    (s : Finset (Σ b, (A.block b).Label)) :
    ∃ d : A.J → ℂ, ∀ a ∈ s, ∑ j, (A.mult a j : ℂ) * d j = c a := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact ⟨0, by simp⟩
    obtain ⟨a,ha,hm⟩ := s.exists_max_image (fun a => A.weight (A.head a)) h
    obtain ⟨d,hd⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
    let t := c a - ∑ j, (A.mult a j : ℂ) * d j
    refine ⟨fun j => d j + if j = A.head a then t else 0, ?_⟩
    intro b hb
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases e : b = a
    · subst b
      rw [A.diagonal, Nat.cast_one, one_mul]
      exact add_sub_cancel _ _
    · have hz : A.mult b (A.head a) = 0 := by
        by_contra hz
        exact (hm b hb).not_gt (A.lower b (A.head a) hz (A.head.injective.ne (Ne.symm e)))
      rw [hz, Nat.cast_zero, zero_mul, add_zero]
      exact hd b (Finset.mem_erase.mpr ⟨e,hb⟩)

private theorem interpolate (sep : Spectral.FiniteRankSeparationStatement.{0,z,0})
    (c : (Σ b, (A.block b).Label) → ℂ) : ∃ f : U, ∀ a, A.standard a f = c a := by
  obtain ⟨d,hd⟩ := A.solve c Finset.univ
  obtain ⟨f,hf⟩ := A.irreducible sep d
  exact ⟨f, fun a => by simpa only [standard, hf] using hd a (Finset.mem_univ _)⟩

end StandardTraces

theorem standardTraceInterpolation : StandardTraceInterpolationStatement.{i,z,y} := by
  intro sep loc H _ _ M U I A
  refine ⟨A.irreducible sep, A.interpolate sep, ?_⟩
  intro Q T hT c
  choose d hd using fun b => loc.1 (A.block b) (fun r => c (A.orbit ⟨b,r⟩))
  obtain ⟨f,hf⟩ := A.interpolate sep (fun a => d a.1 a.2)
  have hraw (r : Σ b, ↥(A.block b).selected) : A.raw r f = c (A.orbit r) := by
    rcases r with ⟨b,r⟩
    simpa only [StandardTraces.raw, hf] using hd b r
  obtain ⟨h,ht⟩ := hT f
  refine ⟨⟨A.average f, h⟩, fun i => ?_⟩
  have hn : (Fintype.card A.Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ht, hraw, A.belongs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn]

end Langlands.Stabilization.Global
