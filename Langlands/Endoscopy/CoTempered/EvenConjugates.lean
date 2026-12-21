import Langlands.Endoscopy.CoTempered.EvenSystem
import Langlands.Endoscopy.CoTempered.FirstWitnessInputs
import Langlands.Representation.Aubert.General.ConjugateParabolic

/-! # Conjugates of the full system and the small-dimensional endpoints -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General
universe u v

namespace ClassicalParabolics.ComponentSystem
variable {E G : Type u} [Field E] [TopologicalSpace E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H : Subgroup G} {C : ClassicalParabolics E G}

private def move (g : G) : Subgroup G ≃o Subgroup G where
  toFun := conjugateSubgroup g
  invFun := conjugateSubgroup g⁻¹
  left_inv M := by ext x; simp [mul_assoc]
  right_inv M := by ext x; simp [mul_assoc]
  map_rel_iff' := by
    intro M N
    change conjugateSubgroup g M ≤ conjugateSubgroup g N ↔ M ≤ N
    refine ⟨fun h x hx => ?_, fun h => Subgroup.comap_mono h⟩
    have hy := h (show g * x * g⁻¹ ∈ conjugateSubgroup g M by simp [mul_assoc,hx])
    simpa [mul_assoc] using hy

/-- All conjugates of members of a classical parabolic family. -/
def orbit (C : ClassicalParabolics E G) : Set (Subgroup G) :=
  {P | ∃ g : G, ∃ Q ∈ C.parabolic, conjugateSubgroup g Q = P}

omit [IsTopologicalGroup G] in
/-- Maximality in the orbit family implies maximality in any chosen frame. -/
theorem maximal_frame (P : Subgroup G) (h : Maximal (fun Q => Q ∈ orbit C ∧ Q ≠ ⊤) P)
    (g : G) (Q : Subgroup G) (hQ : Q ∈ C.parabolic) (e : conjugateSubgroup g Q = P) :
    Maximal (fun R => R ∈ C.parabolic ∧ R ≠ ⊤) Q := by
  subst P
  have htop (R : Subgroup G) : conjugateSubgroup g R = ⊤ ↔ R = ⊤ :=
    by
      change move g R = ⊤ ↔ R = ⊤
      simpa only [map_top] using (show move g R = move g ⊤ ↔ R = ⊤ from (move g).injective.eq_iff)
  refine ⟨⟨hQ, mt (htop Q).mpr h.1.2⟩, ?_⟩
  rintro R ⟨hR,hne⟩ hQR
  exact (move g).le_iff_le.mp (h.2 ⟨⟨g,R,hR,rfl⟩,mt (htop R).mp hne⟩
    ((move g).monotone hQR))

/-- Inverse conjugation identifies the Levi of a conjugate with the original Levi. -/
def moveLevi {Q : Subgroup G} (L : ClassicalLevi E Q) (g : G) :
    ClassicalLevi E (conjugateSubgroup g Q) where
  M := conjugateSubgroup g L.M
  U := conjugateSubgroup g L.U
  decomp := L.decomp.conjugate g
  closed := isClosed_conjugateSubgroup g L.closed
  k := L.k
  pos := L.pos
  H := L.H
  equiv := (conjugationEquiv g (mem_conjugateSubgroup g L.M)).trans L.equiv

variable (S : C.ComponentSystem H)

/-- One presentation of a maximal member of the orbit family. -/
structure Frame (C : ClassicalParabolics E G) (P : Subgroup G) where
  g : G
  Q : Subgroup G
  maxQ : Maximal (fun R => R ∈ C.parabolic ∧ R ≠ ⊤) Q
  eq : conjugateSubgroup g Q = P

def frame (P : Subgroup G) (h : Maximal (fun Q => Q ∈ orbit C ∧ Q ≠ ⊤) P) : Frame C P :=
  let a := h.1.1
  let b := a.choose_spec
  ⟨a.choose,b.choose,maximal_frame P h a.choose b.choose b.choose_spec.1 b.choose_spec.2,
    b.choose_spec.2⟩

def Frame.levi {P : Subgroup G} (a : Frame C P) : ClassicalLevi E P :=
  a.eq ▸ moveLevi (C.levi a.Q a.maxQ) a.g

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem stable (D : Aubert.Twisted.IndexTwo H) (g x : G) :
    x ∈ H ↔ g⁻¹ * x * g ∈ H := by
  rw [D.mul_mem_iff, D.mul_mem_iff, H.inv_mem_iff]
  tauto

def Frame.component (S : C.ComponentSystem H) {P : Subgroup G} (a : Frame C P) : a.levi.Component H := by
  rcases a with ⟨g,Q,h,rfl⟩
  let L := C.levi Q h
  let A := S.component Q h
  change (moveLevi L g).Component H
  refine ⟨fun x hx => (stable S.index g x).mpr (A.radical
    ((mem_conjugateSubgroup g L.U x).mp hx)), A.K, fun x => ?_⟩
  exact (stable S.index g x.val).trans (A.mem (conjugationEquiv g
    (mem_conjugateSubgroup g L.M) x))

include S in
theorem Frame.closed {P : Subgroup G} (a : Frame C P) : IsClosed (a.levi.M : Set G) := by
  rcases a with ⟨g,Q,h,rfl⟩
  exact isClosed_conjugateSubgroup g (S.closed Q h)

/-- The system of conjugates with the coordinates from a chosen presentation. -/
def conjugates (C : ClassicalParabolics E G) : ClassicalParabolics E G where
  parabolic := orbit C
  levi P h := (frame P h).levi

def onConjugates (S : C.ComponentSystem H) : (conjugates C).ComponentSystem H where
  index := S.index
  opened := S.opened
  component P h := Frame.component S (frame P h)
  closed P h := Frame.closed S (frame P h)

end ClassicalParabolics.ComponentSystem

namespace ClassicalParabolics
variable {E G : Type u} [Field E] [TopologicalSpace E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- The parabolic system of the trivial residual group, including split O in dimension zero. -/
def trivialSystem (E G : Type u) [Field E] [TopologicalSpace E] [Group G] [TopologicalSpace G]
    [Subsingleton G] : ClassicalParabolics E G where
  parabolic := Set.univ
  levi P h := (h.1.2 (top_unique (fun x _ => (Subsingleton.elim (1 : G) x) ▸ P.one_mem))).elim

theorem endpoints (C : ClassicalParabolics E G) (ht : ∀ P ∈ C.parabolic, P = ⊤)
    (T : LocalFieldData E) (π π' : SmoothRep.{0,u,v} ℂ G) :
    C.CasselmanNonnegative T π ∧ C.AubertExponentReflection T π π' := by
  have hn (s : ℝ) : ¬ C.OccursTwist T π (fun _ _ => True) s := by
    rintro ⟨P,hP,-⟩
    exact hP.1.2 (ht P hP.1.1)
  exact ⟨fun s h => (hn s h).elim, fun s h => (hn s h).elim⟩

theorem dimension_zero [Subsingleton G] (T : LocalFieldData E) (π π' : SmoothRep.{0,u,v} ℂ G) :
    (trivialSystem E G).CasselmanNonnegative T π ∧
    (trivialSystem E G).AubertExponentReflection T π π' :=
  endpoints _ (fun P _ => top_unique (fun x _ => (Subsingleton.elim (1 : G) x) ▸ P.one_mem)) T π π'

end ClassicalParabolics
end Langlands.Endoscopy.CoTempered

namespace Langlands.Endoscopy.ClassicalTits.Even.FullSystem
open CoTempered CoTempered.ClassicalParabolics.ComponentSystem Aubert.General
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.ClassicalTits.Even.PadicFull
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

/-- All full-group conjugates of standard full even orthogonal parabolics. -/
abbrev allFlags (m : ℕ) (d : F.Carrierˣ) := conjugates (standard m d)

def allSystem (m : ℕ) (d : F.Carrierˣ) : (allFlags m d).ComponentSystem (special m d) :=
  (system m d).onConjugates

theorem binary (T : LocalFieldData F.Carrier) (π π' : SmoothRep.{0,u,v} ℂ (fullPoints 0 d)) :
    (standard 0 d).CasselmanNonnegative T π ∧ (standard 0 d).AubertExponentReflection T π π' := by
  apply ClassicalParabolics.endpoints
  rintro P ⟨s,rfl⟩
  exact fullP_binary s

theorem binary_all (T : LocalFieldData F.Carrier) (π π' : SmoothRep.{0,u,v} ℂ (fullPoints 0 d)) :
    (allFlags 0 d).CasselmanNonnegative T π ∧ (allFlags 0 d).AubertExponentReflection T π π' := by
  apply ClassicalParabolics.endpoints
  rintro P ⟨g,Q,⟨s,rfl⟩,rfl⟩
  rw [fullP_binary]
  ext x
  simp

end Langlands.Endoscopy.ClassicalTits.Even.FullSystem
