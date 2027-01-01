import Langlands.Stabilization.Geometric.Descent.UnipotentRowSource
import Langlands.Stabilization.Geometric.Descent.TransferMatching

/-! # Stable unipotent labels at individual endoscopic data -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

namespace Langlands.Stabilization.Geometric.Descent.UnipotentSource

open Transfer

variable {F : Type} [Field F] [NumberField F] {P : CoefficientSystem.{0,0,0,0} F}
    {W : P.Resolved} {A : CoefficientCase.{0,0,0,0} F} (hA : A ∈ W.cases)

/-- The distinguished group occupies `none`. Its labels will only be
used when it is quasi-split. -/
def problem (hA : A ∈ W.cases) : Option A.C.proper.reps.Index → CoefficientCase.{0,0,0,0} F
  | none => A
  | some e => A.auxiliary e ((W.lowerFamilies hA).C e)

theorem problem_mem (e : Option A.C.proper.reps.Index) : problem hA e ∈ W.cases := by
  cases e with
  | none => exact hA
  | some e => exact W.auxiliary_mem hA e

def project (hA : A ∈ W.cases) : ∀ e, ↥(problem hA e).D.Δ → Option A.D.ΔE
  | none, d => some d.val
  | some e, d => (A.C.proper.aux e).image d

/-- A visible label has an image, with no choice of target coordinate
or restriction to nonzero stable coefficients. -/
abbrev Visible (hA : A ∈ W.cases) (e : Option A.C.proper.reps.Index) :=
  {d : ↥(problem hA e).D.Δ // (problem hA e).G.toMultipleGroup.IsQuasiSplit ∧
    d.val ∈ (problem hA e).C.Δunip ∧ ∃ b, project hA e d = some b}

def stable (hA : A ∈ W.cases) (e : Option A.C.proper.reps.Index) (d : Visible hA e) :
    StableLeviLabel.{0,0,0,0} F A.V where
  B := problem hA e
  places := by cases e <;> rfl
  quasi := d.property.1
  δ := d.val
  elliptic := d.property.2.1.1
  admissible := (problem hA e).D.admissibleΔE_of_identity _ d.property.2.1.2

theorem stable_unipotent (e : Option A.C.proper.reps.Index) (d : Visible hA e) :
    (stable hA e d).δ.val ∈ (stable hA e d).B.D.Δunip :=
  ⟨((problem hA e).D.mem_ΔEunipSupport_iff_part _).mpr d.property.2.1.2, d.val.property⟩

variable (ht : ∀ e, (A.C.proper.aux e).ToralImages)

/-- Read the stable label before applying the image map. -/
def read (hA : A ∈ W.cases) (ht : ∀ e, (A.C.proper.aux e).ToralImages) :
    Index A → Σ e, Visible hA e
  | .inl i => ⟨some i.val.val.1.1, i.val.val.1.2, (A.C.proper.aux i.val.val.1.1).quasiSplit,
      ⟨((W.lowerFamilies hA).uses _ _).1.mp i.property.1,
       ((ht i.val.val.1.1).preservesIdentity _ _ i.val.property).mpr
        (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec⟩,
      _, i.val.property⟩
  | .inr i => ⟨none, ⟨⟨A.ζ.identityPart A.V, i.val⟩, i.property.2.2⟩, i.property.1,
      ⟨i.property.2,(A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec⟩, _, rfl⟩

theorem read_label (i : Index A) :
    stable hA (read hA ht i).1 (read hA ht i).2 = label hA i := by cases i <;> rfl

theorem read_project (i : Index A) :
    project hA (read hA ht i).1 (read hA ht i).2.val = some (image i) := by
  cases i with
  | inl i => exact i.val.property
  | inr _ => rfl

theorem read_injective : Function.Injective (read hA ht) := by
  rintro (⟨⟨⟨⟨e,d⟩,j⟩,hj⟩,h⟩|⟨i,hi⟩) (⟨⟨⟨⟨e',d'⟩,k⟩,hk⟩,h'⟩|⟨i',hi'⟩) he
  · obtain rfl : e = e' := Option.some.inj (congrArg Sigma.fst he)
    obtain rfl : d = d' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj he).2)
    obtain rfl : j = k := eq_of_heq (Sigma.mk.inj (Option.some.inj (hj.symm.trans hk))).2
    rfl
  · cases (show some e = none from congrArg Sigma.fst he)
  · cases (show none = some e' from congrArg Sigma.fst he)
  · have hd : (⟨A.ζ.identityPart A.V,i⟩ : A.D.ΔE) = ⟨A.ζ.identityPart A.V,i'⟩ :=
      congrArg (fun x : Visible hA none => x.val.val) (eq_of_heq (Sigma.mk.inj he).2)
    obtain rfl : i = i' := eq_of_heq (Sigma.mk.inj hd).2
    rfl

theorem read_surjective : Function.Surjective (read hA ht) := by
  rintro ⟨_|e, ⟨d,hq,⟨he,hu⟩,b,hb⟩⟩
  · change ↥A.D.Δ at d
    rcases d with ⟨⟨p,y⟩,hd⟩
    have hp : p = A.ζ.identityPart A.V :=
      (A.ζ.existsUnique_unipotentPart A.V).unique hu
        (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec
    subst p
    exact ⟨.inr ⟨y,hq,he⟩,rfl⟩
  · rcases b with ⟨p,y⟩
    have hp : p = A.ζ.identityPart A.V :=
      (A.ζ.existsUnique_unipotentPart A.V).unique
        (((ht e).preservesIdentity d _ hb).mp hu)
        (A.ζ.existsUnique_unipotentPart A.V).exists.choose_spec
    subst p
    exact ⟨.inl ⟨⟨(⟨e,d⟩,y),hb⟩, ((W.lowerFamilies hA).uses _ _).1.mpr he,
      (A.C.proper.aux e).basis.admissibleΔE_of_identity _ hu⟩,rfl⟩

def visibleEquiv (hA : A ∈ W.cases) (ht : ∀ e, (A.C.proper.aux e).ToralImages) :
    Index A ≃ Σ e, Visible hA e :=
  Equiv.ofBijective (read hA ht) ⟨read_injective hA ht, read_surjective hA ht⟩

def tests (hA : A ∈ W.cases) (hm : A.C.proper.Matches) :
    ∀ e, TestTransfer A.D (problem hA e).D
  | none => TestTransfer.principal A.D
  | some e => TestTransfer.proper (A.C.proper.aux e) (hm e)

theorem entry (hm : A.C.proper.Matches) (i : Index A) (a : A.D.Γ) :
    (tests hA hm (read hA ht i).1).entry (read hA ht i).2.val a = A.D.transfer (image i) a := by
  have he (e : Option A.C.proper.reps.Index) : (tests hA hm e).image = project hA e := by
    cases e <;> rfl
  rw [TestTransfer.entry, he, read_project]
  rfl

end Langlands.Stabilization.Geometric.Descent.UnipotentSource
