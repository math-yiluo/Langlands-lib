import Langlands.Stabilization.Geometric.Descent.TransferProbes
import Langlands.Stabilization.Geometric.Descent.ProperClass
import Langlands.Stabilization.Geometric.Descent.DerivedMatching

/-! # Transfer rows on the two sides of a change of central data -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {S V : Finset (Place F)} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {Z' : GlobalCentralTorus H} {ζ' : Z'.Character}
    {U : GeometricTests ζ' V} {E : DistributionBasis ζ' V U}

namespace Transfer

/-- The part of auxiliary transfer used to read an extended factor. The
 two sets of places can be presented separately for transport by equality. -/
structure TestTransfer (D : DistributionBasis ζ S T) (E : DistributionBasis ζ' V U) where
  Match : T.space → U.space → Prop
  total : ∀ f, ∃ g, Match f g
  image : ↥E.Δ → Option D.ΔE
  eval : ∀ f g, Match f g → ∀ b : ↥E.Δ, E.endoscopic b.val g = form D (image b) f

namespace TestTransfer

/-- Include a proper datum with its specified transfer relation. -/
def proper (A : AuxiliaryTransfer D) (h : A.HasTransfer ∧ A.MatchesBasis) :
    TestTransfer D A.basis where
  Match := A.Match
  total := h.1.1
  image := A.image
  eval f g hg b := by
    rw [h.2 f g hg b]
    cases A.image b <;> rfl

/-- Identity datum on stable coordinates. -/
def principal (D : DistributionBasis ζ S T) : TestTransfer D D where
  Match := Eq
  total f := ⟨f, rfl⟩
  image b := some b.val
  eval _ _ h _ := by subst_vars; rfl

def entry (P : TestTransfer D E) (b : ↥E.Δ) (a : D.Γ) : ℂ := row D (P.image b) a

theorem principal_entry (b : ↥D.Δ) (a : D.Γ) : (principal D).entry b a = D.transfer b.val a := rfl

theorem support (P : TestTransfer D E) (b : ↥E.Δ)
    (h : ∀ e, P.image b = some e → ζ.IsUnipotentPart S e.1) :
    ∀ a ∈ (row D (P.image b)).support, a ∈ D.Γunip := by
  cases he : P.image b with
  | none => simp [row]
  | some e =>
    exact (D.mem_ΔEunipSupport_iff e).mp ((D.mem_ΔEunipSupport_iff_part e).mpr (h e he))

variable {L K : StableLeviLabel.{0,0,0,0} F V}

def pull (h : L = K) (P : TestTransfer D K.B.D) : TestTransfer D L.B.D := h.symm ▸ P

theorem pull_entry (h : L = K) (P : TestTransfer D K.B.D) (b : ↥L.B.D.Δ) (a : D.Γ) :
    (pull h P).entry b a = P.entry ((h ▸ id : ↥L.B.D.Δ → ↥K.B.D.Δ) b) a := by
  subst K
  rfl

end TestTransfer

/-- Realize a derived coordinate in the central data used for transfer.
 The relation concerns tests on the two versions of the stable descendant. -/
structure DerivedChange (B : DerivedBasis D) (E : DistributionBasis ζ' V U) where
  relates : T.space → U.space → Prop
  label : ↥B.labels → ↥E.Δunip
  eval : ∀ b : ↥B.labels, ∀ f g, relates f g →
    D.endoscopic b.val.val f = E.endoscopic (label b).val g

namespace DerivedChange

def same (B : DerivedBasis D) : DerivedChange B D where
  relates := Eq
  label b := b.val
  eval _ _ _ h := by subst_vars; rfl

open TrivialQuotient

variable {W : GeometricTests (globalCharacter H) V}
    {A : DistributionBasis (globalCharacter H) V W} {B : DerivedBasis A} {C : DerivedBasis E}

def ofMatching (P : DerivedMatching B C) (h : P.Aligned) : DerivedChange B E where
  relates := C.sameGerm P.plain
  label b := (P.labels h b).val
  eval b := (P.labels_iff h b _).mp rfl

def inverse (P : DerivedMatching B C) (h : P.Aligned) : DerivedChange C A where
  relates f g := C.sameGerm P.plain g f
  label b := ((P.labels h).symm b).val
  eval b f g hfg := ((P.labels_iff h _ b).mp ((P.labels h).apply_symm_apply b) g f hfg).symm

end DerivedChange
end Transfer

namespace ProperRow.Model

open Transfer

variable {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F}
    {a : A.D.Γ} {ha : A ∈ W.cases} {x : ↥(properRows A a)} (X : Model ha x)

/-- Use the auxiliary transfer on the precise basis in the Jordan decomposition. -/
def testTransfer (hm : A.C.proper.Matches) : TestTransfer A.D X.D :=
  TestTransfer.pull X.identifies (TestTransfer.proper (aux x) (hm _))

theorem entry_jordan (hm : A.C.proper.Matches) (d : X.Lifts) (b : X.Unipotent d) :
    (X.testTransfer hm).entry (X.jordan d b) a = factor (A := A) a (X.pair d b) := by
  unfold testTransfer
  rw [TestTransfer.pull_entry]
  change Transfer.row A.D ((aux x).image (X.pair d b).2) a =
    match (aux x).image (X.pair d b).2 with
    | some e => A.D.transfer e a
    | none => 0
  cases (aux x).image (X.pair d b).2 <;> rfl

end ProperRow.Model
end Langlands.Stabilization.Geometric.Descent
