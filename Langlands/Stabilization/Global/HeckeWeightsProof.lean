import Langlands.Stabilization.Global.HeckeWeights

/-! # Proof of the discrete character sum over simple endoscopic data -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i w

/-- The integrated operator of a zero test has trace zero. -/
private theorem TestAction.trace_act_eq_zero {H : Type} [Group H] [TopologicalSpace H]
    {M : HaarData H} {Q : Submodule ℂ (H → ℂ)} (T : TestAction.{0} M Q) {f : Q} (hf : f = 0) :
    operatorTrace (T.act f) = 0 := by
  have h : T.act f = 0 := by
    subst hf
    ext v
    rw [T.integrated]
    simp
  rw [h]
  simp [operatorTrace, traceIn]

section Expansion

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}

namespace HeckeSystem.SimpleFamily

variable (J : B.SimpleFamily P C' L a) (t : ℝ) (c : Z.U.CA Z.D)

/-- A term of the expansion over a simple datum is the endoscopic coefficient
times the multiplicity times the character of the copy. -/
private theorem expansion_term (M : J.Models t c) (e : J.simple) (b : J.fibre t c e)
    (Y : J.system.Fam) :
    (J.expansion t c M).term ⟨e, b⟩ Y = B.iota e.val * (((J.stage e).D.mult b.val : ℂ) *
      (J.stage e).D.character b.val (B.representatives J.datum J.ell J.σ Y e.val)) := by
  have hc := (M ⟨e, b⟩).property.2.2 (J.system.member e.val Y)
  have hco : B.iota e.val = (J.weight e : ℂ) := J.coefficient e
  have key : ((J.weight e * ((J.stage e).D.mult b.val : ℝ) : ℝ) : ℂ) *
      operatorTrace ((M ⟨e, b⟩).val.act (J.system.member e.val Y)) =
      (J.weight e : ℂ) * (((J.stage e).D.mult b.val : ℂ) *
        operatorTrace ((M ⟨e, b⟩).val.act (J.system.member e.val Y))) := by
    push_cast
    ring
  refine key.trans ?_
  exact congrArg₂ (· * ·) hco.symm
    (congrArg (fun z => ((J.stage e).D.mult b.val : ℂ) * z) hc)

/-- The inner sum at a datum is the weighted trace of the discrete compression. -/
private theorem expansion_piece (hmult : HeckeMultiplicityStatement.{0}) (hT : J.Traceable t c)
    (M : J.Models t c) (e : E) (Y : J.system.Fam) :
    (J.expansion t c M).piece e Y = J.traced t c e Y := by
  unfold FamilySystem.PositiveExpansion.piece HeckeSystem.SimpleFamily.traced
  by_cases he : e ∈ J.simple
  · rw [dite_eq_left he]
    let e' : J.simple := ⟨e, he⟩
    have h1 := (((hmult (J.stage e').D (B.M e).T.transfer.val t c).2.1
      (B.representatives J.datum J.ell J.σ Y e)
      (hT e' (B.representatives J.datum J.ell J.σ Y e))).2).mul_left (B.iota e)
    refine HasSum.tsum_eq (((sigma_mk_injective (i := e')).hasSum_iff
      (f := fun l : J.Index t c =>
        if (J.expansion t c M).coord l = e then (J.expansion t c M).term l Y else 0) ?_).1 ?_)
    · rintro ⟨⟨e1, he1⟩, b⟩ hl
      refine ite_eq_right ?_
      rintro (rfl : e1 = e)
      exact hl ⟨b, rfl⟩
    · convert h1 using 1
      funext b
      show (if (J.expansion t c M).coord ⟨e', b⟩ = e then
        (J.expansion t c M).term ⟨e', b⟩ Y else 0) = _
      refine (ite_eq_left (show (J.expansion t c M).coord ⟨e', b⟩ = e from rfl)).trans ?_
      exact J.expansion_term t c M e' b Y
  · rw [dite_eq_right he]
    refine (tsum_congr fun l => ?_).trans tsum_zero
    refine ite_eq_right ?_
    rintro rfl
    exact he l.1.property

/-- A family bound meets finitely many indices: those over the active simple
data whose characters do not vanish on the bound there. -/
private theorem expansion_bounded (M : J.Models t c) (hB : J.Bounded t c) :
    (J.expansion t c M).Bounded := by
  intro b
  choose U hU using hB
  refine ⟨(b.active.subtype (· ∈ J.simple)).sigma fun e =>
    if h : e.val ∈ b.active then U e (b.bound e.val h) else ∅, ?_⟩
  rintro Y ⟨hzero, hbound⟩ ⟨e, x⟩ hl
  show ((J.weight e * ((J.stage e).D.mult x.val : ℝ) : ℝ) : ℂ) *
      operatorTrace ((M ⟨e, x⟩).val.act (J.system.member e.val Y)) = 0
  by_cases he : e.val ∈ b.active
  · have hx : x ∉ U e (b.bound e.val he) := by
      intro hx
      refine hl (Finset.mem_sigma.2 ⟨Finset.mem_subtype.2 he, ?_⟩)
      show x ∈ (if h : e.val ∈ b.active then U e (b.bound e.val h) else ∅)
      rw [dite_eq_left he]
      exact hx
    rw [(M ⟨e, x⟩).property.2.2 (J.system.member e.val Y),
      hU e (b.bound e.val he) (J.system.member e.val Y) (hbound e.val he) x hx, mul_zero]
  · exact mul_eq_zero_of_right _ (TestAction.trace_act_eq_zero _ (hzero e.val he))

/-- Finite multiplicity spaces give strictly positive coefficients. -/
private theorem expansion_pos (hmult : HeckeMultiplicityStatement.{0}) (M : J.Models t c)
    (hF : J.FiniteMultiplicity t c) (l : J.Index t c) : 0 < (J.expansion t c M).c l := by
  have hm := (hmult (J.stage l.1).D (B.M l.1.val).T.transfer.val t c).1 l.2.val (hF l.1 l.2)
  show 0 < J.weight l.1 * ((J.stage l.1).D.mult l.2.val : ℝ)
  exact mul_pos (J.positive l.1) (Nat.cast_pos.2 hm)

end HeckeSystem.SimpleFamily

end Expansion

open HeckeSystem.SimpleFamily in
/-- Proof of `HeckeWeightsStatement`. -/
theorem heckeWeights : HeckeWeightsStatement.{u,i,w} := by
  intro hmult hlead hpos F _ _ K _ _ _ A N Z E W _ _ L a B P C' J t c hT
  have hreal : ∀ l : J.Index t c, ∃ π, (J.stage l.1).D.Realizes l.2.val (J.stage l.1).σ π :=
    fun l => (hmult (J.stage l.1).D (B.M l.1.val).T.transfer.val t c).2.2 (hT l.1) l.2 _
  refine ⟨⟨fun l => ⟨(hreal l).choose, (hreal l).choose_spec⟩⟩, fun M => ?_⟩
  have hpiece := J.expansion_piece t c hmult hT M
  refine ⟨hpiece, J.expansion_bounded t c M, J.expansion_pos t c hmult M, ?_⟩
  intro hB hF hiso hzero e
  have hc0 : ∀ l, (J.expansion t c M).c l = 0 :=
    ((hpos hlead).2 J.system (J.expansion t c M) (J.expansion_bounded t c M hB)).2 hiso
      fun Y => (tsum_congr fun e => hpiece e Y).trans (hzero Y)
  have hempty : J.fibre t c e = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    exact (J.expansion_pos t c hmult M hF ⟨e, ⟨x, hx⟩⟩).ne' (hc0 _)
  refine ⟨hempty, fun f => ?_⟩
  have hs := ((hmult (J.stage e).D (B.M e.val).T.transfer.val t c).2.1 f (hT e f)).2
  have : IsEmpty ↥(J.fibre t c e) := Set.isEmpty_coe_sort.2 hempty
  exact hs.unique hasSum_empty

end Langlands.Stabilization.Global
