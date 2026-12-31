import Langlands.Stabilization.Global.StandardComposition
import Langlands.LinearAlgebra.FiniteRankTraceExact
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # Trace additivity for the ordinary composition flag -/

noncomputable section
set_option autoImplicit false
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Stabilization.Global
universe b l z

namespace TestFlag
variable {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
  {U : Submodule ℂ (H → ℂ)} {D : TestIdeal U} {J : Type}
  {π : J → TestAction.{z} M U} {C : ∀ j, TestCore D (π j)}
  {P : TestAction.{l} M U} {V : Submodule ℂ P.V} {m : J →₀ ℕ}

private theorem on_space {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : U) (e : E →ₗ[ℂ] P.V) (he : Function.Injective e)
    (T : Module.End ℂ E) (ht : ∀ x, P.act f (e x) = e (T x))
    (S : Submodule ℂ E) [FiniteDimensional ℂ S] (hs : ∀ x, P.act f x ∈ S.map e) :
    ∃ L : finiteRankEnd E, L.val = T ∧ operatorTrace (P.act f) = FiniteRankEnd.trace L := by
  have hr : T.range ≤ S := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨v,hv,h⟩ := hs (e x)
    exact he (h.trans (ht x)) ▸ hv
  let L : finiteRankEnd E := ⟨T,(mem_finiteRankEnd_iff T).mpr
    (Submodule.finiteDimensional_of_le hr)⟩
  refine ⟨L,rfl,?_⟩
  rw [FiniteRankEnd.trace_eq_subspace L S hr]
  exact operatorTrace_eq_trace_of_range (P.act f) (P.traceClass f) e he S _ hs
    (fun v => ht v.val)

private theorem stable (h : TestFlag P C V m) (f : U) (x : V) : P.act f x.val ∈ V := by
  cases h with
  | nil => rw [show x = 0 from Subsingleton.elim _ _]; simp
  | step _ _ hs => exact hs f x

private theorem trace (h : TestFlag P C V m) (f : U)
    (hf : FiniteDimensional ℂ (P.act f).toLinearMap.range)
    (L : finiteRankEnd V) (hl : ∀ x : V, P.act f x.val = (L.val x).val) :
    FiniteRankEnd.trace L = m.sum (fun j n => (n : ℂ) * operatorTrace ((π j).act f)) := by
  induction h with
  | nil =>
    have h0 : L = 0 := Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
    simp [h0]
  | @step W V m prev i hs j q onto hq action ih =>
    let T : finiteRankEnd P.V := ⟨_,(mem_finiteRankEnd_iff _).mpr hf⟩
    let K : finiteRankEnd W := ⟨W.subtype.leftInverse.comp (T.val.comp W.subtype),
      (T.property.comp_right W.subtype).comp_left W.subtype.leftInverse⟩
    have hk : ∀ x : W, P.act f x.val = (K.val x).val := by
      intro x
      let y : W := ⟨P.act f x.val, prev.stable f x⟩
      change y.val = (W.subtype.leftInverse (W.subtype y)).val
      rw [LinearMap.leftInverse_apply_of_inj W.ker_subtype]
    obtain ⟨S,hS,hr⟩ := (C j).finite f
    obtain ⟨Q,hQ,htr⟩ := on_space (P := π j) f (C j).emb (C j).injective
      (DistribSMul.toLinearMap ℂ (C j).V (D.incl f)) ((C j).intertwine f) S hr
    have hi : L.val.comp (Submodule.inclusion i) = (Submodule.inclusion i).comp K.val := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext ((hl (Submodule.inclusion i x)).symm.trans (hk x))
    have hj : q.comp L.val = Q.val.comp q := by
      rw [hQ]
      apply LinearMap.ext
      intro x
      have e : L.val x = ⟨P.act f x.val,hs f x⟩ := Subtype.ext (hl x).symm
      exact (congrArg q e).trans (action f x)
    rw [FiniteRankEnd.trace_shortExact _ q (Submodule.inclusion_injective i) onto hq K L Q hi hj,
      ih K hk, ← htr, Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
      Finsupp.sum_single_index (by simp)]
    simp

private theorem full (h : TestFlag P C V m) (f : U)
    (hf : FiniteDimensional ℂ (P.act f).toLinearMap.range)
    (hr : ∀ x, P.act f x ∈ V) :
    operatorTrace (P.act f) = ∑ j ∈ m.support, (m j : ℂ) * operatorTrace ((π j).act f) := by
  let S := (P.act f).toLinearMap.range.map V.subtype.leftInverse
  have hS : FiniteDimensional ℂ S := Module.Finite.map _ _
  have inv (x : P.V) : V.subtype.leftInverse (P.act f x) = (⟨P.act f x,hr x⟩ : V) :=
    LinearMap.leftInverse_apply_of_inj V.ker_subtype ⟨P.act f x, hr x⟩
  let T := V.subtype.leftInverse.comp ((P.act f).toLinearMap.comp V.subtype)
  have ht (x : V) : P.act f (V.subtype x) = V.subtype (T x) :=
    (congrArg V.subtype (inv x.val)).symm
  have hs (x : P.V) : P.act f x ∈ S.map V.subtype :=
    ⟨_, ⟨P.act f x, ⟨x,rfl⟩, inv x⟩, rfl⟩
  obtain ⟨L,hL,htr⟩ := on_space (P := P) f V.subtype V.subtype_injective T ht S hs
  exact htr.trans (h.trace f hf L (by rw [hL]; exact ht))

end TestFlag

theorem standardComposition : StandardCompositionStatement.{b,l,z} := by
  intro H _ _ M U D J π C B r V m h hf hr f
  exact h.full f (hf f) (hr f)

end Langlands.Stabilization.Global
