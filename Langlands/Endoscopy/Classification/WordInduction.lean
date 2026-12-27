import Langlands.Endoscopy.Classification.WordExpansion
import Langlands.Endoscopy.Classification.ResidualFormsProof

/-! # Obtaining all constituent lists from supported word comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Induction Langlands.Weil.Local Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a

/-- The identity parabolic after identifying the residual group with the target. -/
def ParabolicModel.AtIdentity {L M : LocalGroup.{g}} {J : Type g} [Group J] [TopologicalSpace J]
    (e : M = L) (P : ParabolicModel L.X (J × M.X)) : Prop := by
  subst M
  exact P.IsIdentity

namespace PacketTable.Transfers.Operators
open Presentation
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

/-- Empty presentations can still permute occurrences of equal blocks. -/
def EmptyGeometry (R : D.Operators) (x : Key K) : Prop :=
  ∀ (p : B.Presentation x) (ht : p.t = 0),
    ParabolicModel.AtIdentity (congrArg B.group (p.empty ht)) (R.model p)

theorem EmptyGeometry.wholeModelGeometry (h : R.EmptyGeometry x) :
    (R.model (whole B x)).IsIdentity := h (whole B x) rfl

theorem EmptyGeometry.lists (h : R.EmptyGeometry x) (p : B.Presentation x) (ht : p.t = 0) :
    Nonempty (R.Lists p) := by
  have hr := p.empty ht
  rcases p with ⟨y,same,t,gl,sd,bal,bd,emp,blocks,places,keeps,inserts⟩
  change t = 0 at ht
  change y = x at hr
  subst t y
  let p : B.Presentation x := ⟨x,same,0,gl,sd,bal,bd,emp,blocks,places,keeps,inserts⟩
  have H : (R.model p).IsIdentity := h p rfl
  let T := R.linear
  let U := fun j : Fin p.t => (T.group (B.C.dim (p.gl j))).model (T.rep (p.gl j))
  let σ := FiniteTensor.external fun j => (U j).representation
  have : IsEmpty (Fin p.t) := ⟨fun j => Fin.elim0 j⟩
  let e := PiTensorProduct.isEmptyEquiv (R := ℂ) (s := fun j => U j) (Fin p.t)
  change Nonempty (R.Lists p)
  refine ⟨{ summand := fun _ => PUnit.{o+1}, label := fun c _ => c, splitting := ?_ }⟩
  intro c
  let ρ := (B.group x).model c.val
  let E := (H.evaluation σ e ρ.representation ρ.isSmooth).1.some
  exact {
    inc := fun _ => E.toIntertwiningMap
    proj := fun _ => E.symm.toIntertwiningMap
    retract := fun _ y => E.toLinearEquiv.symm_apply_apply y
    orthogonal := fun j k ne => (ne (Subsingleton.elim j k)).elim
    total := fun y => by
      rw [Fintype.sum_unique]
      exact E.toLinearEquiv.apply_symm_apply y }

/-- Parabolic normalizations and supported comparisons before specifying any
irreducible decomposition of the induced representations. -/
structure NormalizedTests (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop extends R.WordComparisons x F where
  empty : R.EmptyGeometry x
  normalized : ∀ p : B.Presentation x, 0 < p.t → (R.model p).Normalized (B.group x)
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = F 0 h.val
  laws : ∀ p : B.Presentation x, R.ActionLaws p
  even : B.C.kind (B.P x).group = .evenO →
    0 < x.G.degree ∧ (B.group x).haar.Regular ∧
    ∀ (p : B.Presentation x) (z : p.Word) f,
      B.S.OnComponent ((B.P x).family.det (p.component z) + 1) f → R.value p z f = 0

namespace NormalizedTests

private theorem degree (q : B.ProperInduction x) : 0 < x.G.degree :=
  lt_of_le_of_lt (Nat.zero_le q.residual.G.degree) q.smaller

variable (T : R.NormalizedTests x F) (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
include T hd

theorem wholeModel : R.WholeModel x :=
  ((T.laws (whole B x)).descent
    (T.toWordComparisons.kernelTraces (central_det_evenO hd) _)).wholeModel T.empty.wholeModelGeometry

theorem positive (p : B.Presentation x) (ht : 0 < p.t)
    (hu : ∀ c : p.Class, IsUnitarizable (R.ind p c)) : Nonempty (R.Lists p) ∧ B.UnitaryMembers x :=
  WordComparisons.lists_of_unitary.{u,v,w,i,g,r,o,a} (p := p) (R := R)
    T.toWordComparisons hd (T.wholeModel hd) (T.laws p) (degree (p.proper ht)) hu

theorem supported (hu : ∀ p : B.Presentation x, 0 < p.t → ∀ c, IsUnitarizable (R.ind p c)) :
    R.SupportedTests x F := by
  refine ⟨T.toWordComparisons,T.empty.wholeModelGeometry,T.principal,T.laws,?_,T.even⟩
  intro p _
  rcases Nat.eq_zero_or_pos p.t with he | ht
  · exact T.empty.lists p he
  exact (T.positive hd p ht (hu p ht)).1

end NormalizedTests
end PacketTable.Transfers.Operators

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {ψ : G.Param}
    {f : A ((L.table G.extension).P (G.key ψ)).I →
      (L.table G.extension).S.Test ((L.table G.extension).P (G.key ψ)).group → ℂ}
    (below : (L.componentClaims C).Below G) (strings : L.TowerStrings F G.extension)
    (hd : ∀ b, (L.table G.extension).C.dim ((L.table G.extension).C.dualConj b) =
      (L.table G.extension).C.dim b)
    (T : (L.ops G.extension).NormalizedTests (G.key ψ) f)
include below strings hd T

theorem supported_of_strings : (L.ops G.extension).SupportedTests (G.key ψ) f := by
  have forms := L.proper_ind_unitary F below strings ψ
  exact T.supported hd fun q hq => forms (q.proper hq) _ (T.normalized q hq)

theorem selected_of_strings (exists_pos : ¬ (L.table G.extension).DistinctGood (G.key ψ) →
    ∃ q : (L.table G.extension).Presentation (G.key ψ), 0 < q.t) :
    (L.ops G.extension).SelectedMixed (G.key ψ) := by
  apply (supported_of_strings below strings hd T).selected hd
  intro hn
  obtain ⟨q,hq⟩ := exists_pos hn
  exact ⟨q,hq,T.normalized q hq⟩

end LocalSystem
end Langlands.Endoscopy.Classification
