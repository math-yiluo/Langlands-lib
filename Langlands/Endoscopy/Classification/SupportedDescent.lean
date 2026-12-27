import Langlands.Endoscopy.Classification.KernelDescent
import Langlands.Endoscopy.Classification.SelectedMixed

/-! # Operator descent from supported comparisons of intertwining distributions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet ECR.Parabolic Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

theorem central_det_evenO (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (he : B.C.kind (B.P x).group = .evenO) : (B.P x).family.det (Packet.z (B.P x).I) = 0 := by
  rw [B.central_det_degree x hd]
  rw [B.kind, B.group_eq] at he
  generalize x.G = G at he ⊢
  cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
    CharTwo.two_eq_zero, zero_mul, reduceCtorEq]

namespace Presentation

/-- For even orthogonal groups the shifted representative of a kernel word has
trivial determinant. Thus every test on the identity component is allowed. -/
theorem support_kernel (p : B.Presentation x) (z : p.Word) (hz : p.componentHom (p.word z) = 1)
    (hd : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (Packet.z (B.P x).I) = 0)
    (f : B.S.Test (B.P x).group) (hf : ∀ y, ¬ B.S.inIdentity (B.P x).group y → f.val y = 0) :
    B.S.Support (B.P x) (p.component z + (B.P x).sArthur) f := by
  intro he
  let F := (B.P x).family
  have eq : F.centralRelations.mkQ (p.component z) = 0 := by
    rw [p.componentHom_word] at hz
    exact congrArg Multiplicative.toAdd hz
  have hk : F.centralRelations ≤ LinearMap.ker F.det := by
    apply F.descends _ _ (hd he)
    intro j k h
    simp [GoodFamily.det, dimParity, Packet.e]
    exact congrArg (fun n : ℕ => (n : ZMod 2)) (F.dim_eq h)
  have hdet : F.det (p.component z) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at eq
    exact hk eq
  have plus : p.component z + (B.P x).sArthur ∈ F.plus := by
    change F.det _ = 0
    rw [map_add, hdet, zero_add]
    exact (B.P x).det_sArthur
  exact ⟨fun _ => hf,fun h => (h plus).elim⟩

/-- The whole word attached to the shifted component of a kernel word represents
one in the whole normalizer. The two Arthur shifts cancel. -/
theorem whole_of_kernel (p : B.Presentation x) (z : p.Word) (hz : p.componentHom (p.word z) = 1) :
    (whole B x).word (wholeWord B x (p.component z + (B.P x).sArthur)) = 1 := by
  apply Prod.ext
  · change Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ
      (p.component z + (B.P x).sArthur + (B.P x).sArthur)) = 1
    have e : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    rw [add_assoc, e, add_zero]
    rwa [p.componentHom_word] at hz
  · exact whole_weyl _

end Presentation

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

/-- A common value for ordered transfers and a matching expansion for every
operator word. Both comparisons are restricted to the specified support. -/
structure WordComparisons (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop where
  ordered : ∀ s f, B.S.Support (B.P x) s f → ∀ (n : ℕ) (h : Fin n → (D.E x s).Tests),
    MatchesSum (D.E x s) f h → ∑ j, (D.E x s).value (h j) = F s f
  intertwining : ∀ (p : B.Presentation x) (z : p.Word) f,
    let s := p.component z + (B.P x).sArthur
    B.S.Support (B.P x) s f → ∃ (n : ℕ) (h : Fin n → (D.E x s).Tests),
      MatchesSum (D.E x s) f h ∧ ∑ j, (D.E x s).value (h j) = R.value p z f

namespace WordComparisons
variable (T : R.WordComparisons x F)
include T

theorem supported (p : B.Presentation x) (z : p.Word) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) (p.component z + (B.P x).sArthur) f) :
    R.value p z f = F (p.component z + (B.P x).sArthur) f := by
  obtain ⟨n,h,hh,hv⟩ := T.intertwining p z f hf
  exact hv.symm.trans (T.ordered _ f hf n h hh)

theorem whole_value (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hs : B.S.Support (B.P x) s f) : F s f = R.value (whole B x) (wholeWord B x s) f := by
  simpa only [wholeWord_shift] using
    (T.supported (whole B x) (wholeWord B x s) f (by rwa [wholeWord_shift])).symm

theorem kernel_value (hd : B.C.kind (B.P x).group = .evenO →
      (B.P x).family.det (Packet.z (B.P x).I) = 0)
    (p : B.Presentation x) (z : p.Word) (hz : p.componentHom (p.word z) = 1)
    (f : B.S.Test (B.P x).group) (hf : ∀ y, ¬ B.S.inIdentity (B.P x).group y → f.val y = 0) :
    R.value p z f = R.value (whole B x) (wholeWord B x (B.P x).sArthur) f := by
  have hs := p.support_kernel z hz hd f hf
  refine (T.supported p z f hs).trans ((T.whole_value _ f hs).trans
    (R.value_eq_of_word _ ?_ f))
  rw [p.whole_of_kernel z hz]
  apply Eq.symm
  apply Prod.ext
  · change Multiplicative.ofAdd ((B.P x).family.centralRelations.mkQ
      ((B.P x).sArthur + (B.P x).sArthur)) = 1
    have e : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    rw [e, map_zero]
    rfl
  · exact whole_weyl _

/-- The component-kernel test follows without a packet identification, a
splitting, the principal comparison or the all-test intertwining relation. -/
theorem kernelTraces (hd : B.C.kind (B.P x).group = .evenO →
      (B.P x).family.det (Packet.z (B.P x).I) = 0) (p : B.Presentation x) : R.KernelTraces p := by
  intro U hu hi z z' hz hz'
  have hf := (B.group x).indicator_zero U hu hi
  exact (T.kernel_value hd p z hz _ hf).trans
    (T.kernel_value hd p z' (by rw [hz', map_one]) _ hf).symm

end WordComparisons

/-- Inputs to the mixed step using supported comparisons. Only presentations
other than the prescribed whole presentation require a splitting. -/
structure SupportedTests (R : D.Operators) (x : Key K)
    (F : A (B.P x).I → B.S.Test (B.P x).group → ℂ) : Prop extends R.WordComparisons x F where
  geometry : (R.model (whole B x)).IsIdentity
  principal : ∀ f h, (D.L x).matching (D.L x).principal f h →
    (D.L x).extendedTheta f = F 0 h.val
  laws : ∀ p : B.Presentation x, R.ActionLaws p
  lists : ∀ p : B.Presentation x, p ≠ whole B x → Nonempty (R.Lists p)
  even : B.C.kind (B.P x).group = .evenO →
    0 < x.G.degree ∧ (B.group x).haar.Regular ∧
    ∀ (p : B.Presentation x) (z : p.Word) f,
      B.S.OnComponent ((B.P x).family.det (p.component z) + 1) f → R.value p z f = 0

namespace SupportedTests
variable (T : R.SupportedTests x F) (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
include T hd

theorem descent (p : B.Presentation x) : R.Descent p :=
  (T.laws p).descent (T.toWordComparisons.kernelTraces (central_det_evenO hd) p)

open private WholeModel.split from Langlands.Endoscopy.Classification.WholeIsolation

theorem splitting (p : B.Presentation x) : Nonempty (R.Lists p) := by
  by_cases e : p = whole B x
  · subst p
    obtain ⟨S⟩ := WholeModel.split ((T.descent hd (whole B x)).wholeModel T.geometry)
    exact ⟨⟨(wholeCounts B x).Summand,(wholeCounts B x).label,S⟩⟩
  exact T.lists p e

theorem tests : R.DescentTests x := by
  refine ⟨T.geometry,?_,?_,fun p => ⟨T.descent hd p,T.splitting hd p⟩,T.intertwining,?_⟩
  · intro f h hm
    exact (T.principal f h hm).trans (T.toWordComparisons.whole_value 0 _
      (fun _ => ⟨fun _ => h.property,fun hn => (hn ((B.P x).family.plus.zero_mem)).elim⟩))
  · intro s f hs n h hm
    exact (T.ordered s f hs n h hm).trans (T.toWordComparisons.whole_value _ _ hs)
  intro he
  obtain ⟨hp,hr,hv⟩ := T.even he
  refine ⟨hp,hr,central_det_evenO hd he,fun s f hf => hv (whole B x) (wholeWord B x s) f ?_,hv⟩
  rwa [wholeWord_component, map_add, ECR.Parameter.det_sArthur, add_zero]

/-- Outside the distinct good case one normalized positive presentation suffices. -/
theorem selected (hn : ¬ B.DistinctGood x →
    ∃ p : B.Presentation x, 0 < p.t ∧ (R.model p).Normalized (B.group x)) : R.SelectedMixed x :=
  ⟨T.geometry,fun _ => (T.tests hd).tests,fun h => .inl ⟨(T.tests hd).tests,hn h⟩⟩

end SupportedTests
end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
