import Langlands.Endoscopy.Classification.JoinedWords
import Langlands.Endoscopy.Classification.NestedStages

/-! # Comparison of word traces in stages without ambient descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Presentation NestedStages
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1850000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}
    {q p : B.Presentation x} {n : B.Presentation q.residual}

theorem OccurrenceResolution.Carries.product {E : R.OccurrenceResolution q p}
    {a b : q.Normalizer} {c d : p.Normalizer} (ac : E.Carries a c) (bd : E.Carries b d)
    (lq : R.ActionLaws q) (lp : R.ActionLaws p) : E.Carries (a*b) (c*d) := by
  intro k j v
  obtain ⟨_,h₁,h₂⟩ := lq.translates ((B.packet q.residual).toSupport k)
  obtain ⟨_,h₃,h₄⟩ := lp.translates ((B.packet p.residual).toSupport j)
  have es := pairedOp_mul h₁ h₂ (lq.extension _) a b
  have et := pairedOp_mul h₃ h₄ (lp.extension _) c d
  exact (congrArg (E.forward k j) (LinearMap.congr_fun es v)).trans
    ((ac k j (R.pairedOp q ((B.packet q.residual).toSupport k) b v)).trans
      ((congrArg (R.pairedOp p ((B.packet p.residual).toSupport j) c) (bd k j v)).trans
        (LinearMap.congr_fun et (E.forward k j v)).symm))

namespace JoinedTrace

abbrev Stages (R : D.Operators) (h : q.Aligned n) :=
  Equivalences (q := q) (p := joined h) (n := n) R rfl

variable {h : q.Aligned n} (A : Stages R h) (d : R.OccurrenceSplitting n)

abbrev system : R.OccurrenceResolution q (joined h) :=
  resolution (q := q) (p := joined h) (n := n) (h₀ := rfl) A d

abbrev lower (R : D.Operators) (h : q.Aligned n) :=
  inner (q := q) (n := n) (p := joined h) R rfl

abbrev lowerMap (R : D.Operators) (h : q.Aligned n) :=
  residualOp (q := q) (n := n) (p := joined h) R rfl

abbrev outerMap (R : D.Operators) (q : B.Presentation x) (w : q.Weyl) (k : (B.packet q.residual).Occ) :=
  R.selfMap q ⟨w,0⟩ ((B.packet q.residual).toSupport k)

abbrev fullMap (R : D.Operators) (h : q.Aligned n) (z : n.Word) (w : q.Weyl)
    (j : (B.packet (joined h).residual).Occ) :=
  R.selfMap (joined h) (joinWord h z w) ((B.packet (joined h).residual).toSupport j)

/-- Compatibility for the inner operator, using the actual inner word. -/
def Inner : Prop :=
  ∀ z j f, A j (Summands.onSections (R.model q)
      (Summands.tensorRight (R.linear.product q) (lowerMap R h z j)) f) =
    fullMap R h z 1 j (A j f)

/-- Naturality in the residual representation for an outer signed permutation. -/
def Outer : Prop :=
  ∀ w k j (ι : (outer q k).IntertwiningMap (lower R h j)) f,
    A j (Summands.onSections (R.model q) (Summands.tensorRight (R.linear.product q) ι)
      (outerMap R q w k f)) =
    fullMap R h ⟨1,0⟩ w j
      (A j (Summands.onSections (R.model q) (Summands.tensorRight (R.linear.product q) ι) f))

abbrev baseIndex (h : q.Aligned n) := base (q := q) (n := n) (p := joined h) rfl

abbrev positions (h : q.Aligned n) (d : R.OccurrenceSplitting n) :=
  NestedStages.index (q := q) (n := n) (p := joined h) d rfl

theorem scalar (hi : Inner A) (z : n.Word) :
    ∀ k j f, (system A d).forward k j (B.sign q.residual k (n.component z) • f) =
      fullMap R h z 1 j ((system A d).forward k j f) :=
  stageResolution_scalar (π := combined R (joined h)) (positions h d) (R.model q)
    (R.linear.product q) (outer q) (lower R h) (fun j => d.split (baseIndex h j)) A
    (fun k => B.sign q.residual k (n.component z)) (lowerMap R h z)
    (fun j => (fullMap R h z 1 j).toLinearMap) (fun j => d.eigen z (baseIndex h j)) (hi z)

theorem inner_carries (hi : Inner A) (lq : R.ActionLaws q) (z : n.Word) :
    (system A d).Carries
      (q.residualGen (Multiplicative.ofAdd ((B.P q.residual).family.centralRelations.mkQ (n.component z))))
      ((joined h).word (joinWord h z 1)) := by
  intro k j f
  exact (congrArg ((system A d).forward k j) (lq.residual k (n.component z) f)).trans
    (scalar A d hi z k j f)

theorem outer_carries (ho : Outer A) (w : q.Weyl) :
    (system A d).Carries (q.word ⟨w,0⟩) ((joined h).word (joinWord h ⟨1,0⟩ w)) := by
  refine TwoResolutions.ofSplittings_commutes (ρ := combined R q) (π := combined R (joined h))
    (positions h d) (fun j => ((d.split (baseIndex h j)).induceResidual (R.model q)
      (R.linear.product q)).along (A j))
    (fun k => (outerMap R q w k).toLinearMap)
    (fun j => (fullMap R h ⟨1,0⟩ w j).toLinearMap) ?_
  intro j b f
  exact ho w (positions h d ⟨j,b⟩) j ((d.split (baseIndex h j)).inc b) f

private theorem factor (w : q.Weyl) (s : Packet.A (B.P q.residual).I) :
    q.word ⟨w,s⟩ =
      q.residualGen (Multiplicative.ofAdd ((B.P q.residual).family.centralRelations.mkQ s)) *
        q.word ⟨w,0⟩ := by
  refine Prod.ext ?_ ?_ <;> simp [word,residualGen]

theorem value (hi : Inner A) (ho : Outer A) (lq : R.ActionLaws q) (lp : R.ActionLaws (joined h))
    (low : R.ALIR q.residual) (ln : R.ActionLaws n) (z : n.Word) (w : q.Weyl)
    (f : B.S.Test (B.P x).group) :
    R.value q ⟨w,n.component z⟩ f = R.value (joined h) (joinWord h z w) f := by
  obtain ⟨d⟩ := low.occurrenceSplitting ln
  apply (system A d).value
  rw [factor,joinWord_product]
  exact (inner_carries A d hi lq z).product (outer_carries A d ho w) lq lp

theorem lift_word (hi : Inner A) (ho : Outer A) (lq : R.ActionLaws q) (lp : R.ActionLaws (joined h))
    (low : R.ALIR q.residual) (ln : R.ActionLaws n) (u : q.Word) :
    ∃ v : (joined h).Word,
      (B.P x).family.centralRelations.mkQ ((joined h).component v) =
        (B.P x).family.centralRelations.mkQ (q.component u) ∧
      ∀ f, R.value q u f = R.value (joined h) v f := by
  obtain ⟨z,hz⟩ := n.word_lifts ((B.P q.residual).family.centralRelations.mkQ u.s₀)
  have eq : q.word ⟨u.toWeyl,n.component z⟩ = q.word u :=
    Prod.ext (congrArg Multiplicative.ofAdd hz) rfl
  refine ⟨joinWord h z u.toWeyl,?_,fun f => (value_eq_of_word R q eq.symm f).trans
    (value A hi ho lq lp low ln z u.toWeyl f)⟩
  rw [component_joinWord]
  have e := congrArg q.componentHom eq
  rw [componentHom_word,componentHom_word] at e
  exact congrArg Multiplicative.toAdd e

end JoinedTrace
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
