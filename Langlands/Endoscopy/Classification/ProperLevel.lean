import Langlands.Endoscopy.Classification.ProperSections
import Langlands.Endoscopy.Classification.ComponentCosets

/-! # A common compact open level for descent and comparison of two inductions -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p q : B.Presentation x}

/-- One word per kernel element and two words per full component class. -/
abbrev ProperIndex (q : B.Presentation x) :=
  q.componentHom.ker ⊕ (Bool × (B.P x).family.Full)

private theorem finite_index (q : B.Presentation x) : Finite (ProperIndex q) := by
  have : Finite (B.P x).family.Full := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  infer_instance

def kernelWord (q : B.Presentation x) (n : q.componentHom.ker) : q.Word :=
  (q.word_surjective n.val).choose

theorem kernelWord_spec (q : B.Presentation x) (n : q.componentHom.ker) :
    q.word (kernelWord q n) = n.val := (q.word_surjective n.val).choose_spec

/-- Simultaneous evaluations, before imposing any relations among the coordinates. -/
def properValues (R : D.Operators) (p q : B.Presentation x) :
    SchwartzBruhat (B.group x).X →ₗ[ℂ] (ProperIndex q → ℂ) :=
  LinearMap.pi fun i => match i with
    | .inl n => R.wordDistribution q (kernelWord q n)
    | .inr (false,b) => R.wordDistribution p (p.classWord b)
    | .inr (true,b) => R.wordDistribution q (q.classWord b)

structure ProperLevel (R : D.Operators) (p q : B.Presentation x) where
  level : OpenSubgroup (B.group x).X
  compact : IsCompact (level : Set (B.group x).X)
  basis : ∀ d : ZMod 2, LocalGroup.CosetBasis (H := B.group x) (R.properValues p q) d level compact

namespace ProperLevel

theorem exists_inside (R : D.Operators) (p q : B.Presentation x) (U : OpenSubgroup (B.group x).X) :
    ∃ C : R.ProperLevel p q, C.level ≤ U := by
  have := finite_index q
  obtain ⟨V,hv,hu,⟨b⟩⟩ := LocalGroup.CosetBasis.common (H := B.group x) (R.properValues p q) U
  exact ⟨⟨V,hv,b⟩,hu⟩

variable (C : R.ProperLevel p q)

theorem bound (d : ZMod 2) : (C.basis d).n ≤ Nat.card (ProperIndex q) := by
  have := finite_index q
  let _ := Fintype.ofFinite (ProperIndex q)
  simpa only [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card] using (C.basis d).bound

def column (d : ZMod 2) (j : Fin (C.basis d).n) : ProperIndex q → ℂ :=
  R.properValues p q ((C.basis d).test j).val

def Tests : Prop :=
  (∀ n j, C.column 0 j (.inl n) = C.column 0 j (.inl 1)) ∧
  ∀ b d, (B.C.kind (B.P x).group = .evenO → d = (B.P x).family.det (q.component (q.classWord b))) →
    ∀ j, C.column d j (.inr (false,b)) = C.column d j (.inr (true,b))

private theorem detects (d : ZMod 2) (a b : ProperIndex q)
    (h : ∀ j, C.column d j a = C.column d j b) (f : (B.group x).SideTest d) :
    R.properValues p q f.val a = R.properValues p q f.val b := by
  have step := (C.basis d).detects (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a - LinearMap.proj b)
  simp only [LinearMap.sub_apply,LinearMap.proj_apply,sub_eq_zero] at step
  exact step.mpr h f

variable {C}

theorem Tests.kernel (h : C.Tests) : R.KernelTraces q := by
  intro U hu hi z z' hz hz'
  let n : q.componentHom.ker := ⟨q.word z,hz⟩
  let f : (B.group x).SideTest 0 := ⟨(B.group x).indicator U hu,fun y hy =>
    (B.group x).indicator_zero U hu hi y (fun e => hy (ite_eq_left e))⟩
  have h₁ : q.word z = q.word (kernelWord q n) := (kernelWord_spec q n).symm
  have h₂ : q.word (kernelWord q 1) = q.word z' := (kernelWord_spec q 1).trans hz'.symm
  have mid := C.detects 0 (.inl n) (.inl 1) (h.1 n) f
  simp only [properValues,LinearMap.pi_apply,wordDistribution_apply] at mid
  exact (R.value_eq_of_word q h₁ f.val).trans (mid.trans (R.value_eq_of_word q h₂ f.val))

private theorem side_of_support (s : A (B.P x).I) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) (he : B.C.kind (B.P x).group = .evenO) :
    B.S.OnComponent ((B.P x).family.det s) f := by
  intro y hy
  by_cases hs : (B.P x).family.det s = 0
  · exact (hf he).1 hs y (fun e => hy ((ite_eq_left e).trans hs.symm))
  have one : ∀ d : ZMod 2, d ≠ 0 → d = 1 := by decide
  exact (hf he).2 hs y (Classical.byContradiction fun e => hy ((ite_eq_right e).trans (one _ hs).symm))

theorem Tests.agree (h : C.Tests) : R.SectionsAgree p q := by
  intro b f hf
  let L := R.wordDistribution p (p.classWord b)
  let J := R.wordDistribution q (q.classWord b)
  have eq (d : ZMod 2) (hd : B.C.kind (B.P x).group = .evenO →
      d = (B.P x).family.det (q.component (q.classWord b))) (t : (B.group x).SideTest d) :
      L t.val = J t.val := C.detects d (.inr (false,b)) (.inr (true,b)) (h.2 b d hd) t
  unfold sectionValue
  rw [← wordDistribution_apply,← wordDistribution_apply]
  by_cases he : B.C.kind (B.P x).group = .evenO
  · exact eq _ (fun _ => rfl) ⟨f,side_of_support _ f hf he⟩
  let t (d : ZMod 2) : (B.group x).SideTest d :=
    ⟨⟨_,(B.splitComponentTests x).restrict f d⟩,fun _ e => ite_eq_right e⟩
  have split : (f : SchwartzBruhat (B.group x).X) = (t 0).val + (t 1).val := by
    apply Subtype.ext
    funext y
    change f.val y = (if B.S.component (B.P x).group y = 0 then f.val y else 0) +
      (if B.S.component (B.P x).group y = 1 then f.val y else 0)
    have cases : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
    rcases cases (B.S.component (B.P x).group y) with hy | hy <;> simp [hy]
  change L f = J f
  rw [split,map_add,map_add,eq 0 (fun e => (he e).elim) (t 0),eq 1 (fun e => (he e).elim) (t 1)]

end ProperLevel

namespace ProperModel
variable {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}

theorem tests (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q) (ht : 0 < p.t) (hu : 0 < q.t)
    (C : R.ProperLevel p q) : C.Tests := by
  constructor
  · intro n j
    have zero (k : q.componentHom.ker) :
        (B.P x).family.centralRelations.mkQ (q.component (kernelWord q k)) = 0 := by
      have h : q.componentHom (q.word (kernelWord q k)) = 1 := by
        rw [kernelWord_spec]
        exact k.property
      rw [q.componentHom_word] at h
      exact congrArg Multiplicative.toAdd h
    simp only [ProperLevel.column,properValues,LinearMap.pi_apply,wordDistribution_apply]
    rw [← (M.compare q hu).2,← (M.compare q hu).2]
    have a : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
    simp only [ECR.Spectrum.distribution,add_assoc,a,add_zero,zero]
  intro b d hd j
  let f := (C.basis d).test j
  simp only [ProperLevel.column,properValues,LinearMap.pi_apply,wordDistribution_apply]
  apply ProperModel.agree.{u,v,w,i,g,r,o,a} M ht hu b f.val
  intro he
  refine B.S.support_of_component (s := q.component (q.classWord b)) (f := f.val) ?_ he
  exact fun y hy => f.property y (fun e => hy (e.trans (hd he)))

/-- The induction used to prove finite generation and the reference for
comparison can be chosen independently. -/
theorem exists_of_levels (ht : 0 < p.t) (hu : 0 < q.t)
    (gen : ∀ c : q.Class, Module.Finite (MonoidAlgebra ℂ (B.group x).X) (R.ind q c).asModule)
    (laws : ∀ z : B.Presentation x, 0 < z.t → R.ActionLaws z)
    (pairs : B.C.kind (B.P x).group = .evenO → ∀ z : B.Presentation x, 0 < z.t → R.SignedPairs z)
    (unit : ∀ z : B.Presentation x, 0 < z.t → ∀ c : z.Class, IsUnitarizable (R.ind z c))
    (levels : ∀ z : B.Presentation x, 0 < z.t → ∃ C : R.ProperLevel p z, C.Tests) :
    ∃ Q, R.ProperModel.{u,v,w,i,g,r,o,a} x Q ∧
      B.PacketValues x (B.shiftedValues x (R.sectionValue p)) Q := by
  have T (z : B.Presentation x) (hz : 0 < z.t) :
      R.ProperTraces.{u,v,w,i,g,r,o,a} z (R.sectionValue p) := by
    obtain ⟨C,hC⟩ := levels z hz
    exact SectionsAgree.traces.{u,v,w,i,g,r,o,a} hC.agree hz (laws z hz) hC.kernel (fun he => pairs he z hz)
  obtain ⟨Q,hQ⟩ := (ProperTraces.exists_iff.{u,v,w,i,g,r,o,a} (T q hu) (unit q hu)).mpr gen
  exact ⟨Q,⟨ProperTraces.packet_unitary.{u,v,w,i,g,r,o,a} (T p ht) (unit p ht) hQ,
    fun z hz => ProperTraces.compare.{u,v,w,i,g,r,o,a} (T z hz) (unit z hz) hQ⟩,hQ⟩

end ProperModel
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
