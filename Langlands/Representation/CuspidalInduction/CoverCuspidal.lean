import Langlands.Representation.CuspidalInduction.ContractedRadical
import Langlands.Representation.CuspidalInduction.CartanTest

/-! Cuspidality in terms of the Jacquet quotients of the actual lifted
radicals, before any choice of depth or of splitting. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Cohomology
open scoped NNReal
variable {G E T κ V : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    [Field κ] [AddCommGroup V] [Module κ V] {q : E →* G} {π : Representation κ E V}
    (pairs : Subgroup G → Subgroup G → Prop)

def radicals : Set (Subgroup G) := {U | ∃ P, pairs P U}

def canonicalRadicals (q : E →* G) : Set (Subgroup E) :=
  {N | ∃ P U, pairs P U ∧ ∃ t : U →* E, EquivariantLift q P U t ∧ t.range = N}

def Vanishes (π : Representation κ E V) (R : Set (Subgroup E)) :=
  ∀ N ∈ R, Subsingleton (Jacquet.Coinvariants π N)

def GenuineCuspidal (χ : q.ker →* κˣ) (A : SmoothRep κ E) : Prop :=
  A.IsIrreducible ∧ Genuine χ A.representation ∧
    Vanishes A.representation (canonicalRadicals pairs q)

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]
    [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
    (x : T) {r : ℝ≥0} (j : SectionAt q (fun y => D.K y r))
    (contracts : ∀ P U, pairs P U → Contracts P U)

include x contracts in
theorem radicals_paired (r : ℝ≥0) (U : Subgroup G) (h : U ∈ radicals pairs) :
    SectionAt.Paired (fun y => D.K y r) U := by
  obtain ⟨P,hP⟩ := h
  exact (contracts _ _ hP).paired D x r

include contracts in
theorem canonical_iff (ext : Extension q) (N : Subgroup E) :
    N ∈ canonicalRadicals pairs q ↔
      ∃ U, ∃ hu : U ∈ radicals pairs, N = j.above (radicals_paired pairs D x contracts r U hu) := by
  constructor
  · rintro ⟨P,U,hP,t,ht,rfl⟩
    have h := contracts P U hP
    have eq := h.unique ext ht (j.over_equiv (h.paired D x r) (fun z => D.isOpen z r)
      (stable D) h.1)
    exact ⟨U,⟨P,hP⟩,by rw [eq,j.over_range]⟩
  rintro ⟨U,⟨P,hP⟩,rfl⟩
  have h := contracts P U hP
  exact ⟨P,U,hP,_,j.over_equiv (h.paired D x r) (fun z => D.isOpen z r)
    (stable D) h.1,j.over_range _⟩

variable [T2Space G] {p : ℕ}

include x contracts in
theorem cuspidal_support (ext : Extension q) (fg : ZCompact.AlmostFG (Subgroup.center G))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    (esc : Escape q (radicals pairs)) (smooth : IsSmooth π) (irr : π.IsIrreducible)
    (van : Vanishes π (canonicalRadicals pairs q))
    (pro : ∀ y s, IsProPSubgroup p (D.K y s)) (hp : (p : κ) ≠ 0) :
    IsAdmissible π ∧ ∀ (H : CompactOpenData κ E) (v : V), CentralSupport H smooth v := by
  obtain ⟨s,⟨k⟩⟩ := deep_section D hB localLift
  let pa := radicals_paired pairs D x contracts s
  have h (U : Subgroup G) (hu : U ∈ radicals pairs) :
      Subsingleton (Jacquet.Coinvariants π (k.above (pa U hu))) :=
    van _ ((canonical_iff pairs D x k contracts ext _).mpr ⟨U,hu,rfl⟩)
  exact ⟨admissible_of_escape k (stable D) x (D.isOpen x s) esc smooth pa h ext fg irr (pro x s) hp,
    support_of_escape k (stable D) x (D.isOpen x s) esc smooth pa h⟩

end CuspidalInduction.Cover
