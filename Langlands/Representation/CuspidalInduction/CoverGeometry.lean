import Langlands.Representation.CuspidalInduction.LiftReach

/-! Lift a geometry along a fixed section. The strata and all the
retained depths are unchanged. The two extra inputs only concern
the underlying rational groups and their segment and flat data. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}
variable [TopologicalSpace T] [MulAction G T] (D : Geometry G T)
    {r : ℝ≥0} (j : SectionAt q (fun x => D.K x r))

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]

def Covered (s : ℝ≥0) (past : List ℝ≥0) := ∀ c, ∀ F ∈ (D.grid s past).C.offers c,
    SectionAt.Paired (fun x => D.K x r) F.U ∧ SectionAt.Paired (fun x => D.K x r) F.Q

def liftedCover (onto : Function.Surjective q) (s : ℝ≥0) (past : List ℝ≥0) :
    letI := MulAction.compHom T q
    FlatCover (fun x => level D.toDepth j x s) := by
  let _ := MulAction.compHom T q
  exact {
    offers := fun c => {R | ∃ F ∈ (D.grid s past).C.offers c, FlatLift j (r ≤ s) F R}
    contains := by
      rintro c R ⟨F,hf,l⟩
      rw [l.locus]
      exact (D.grid s past).C.contains c F hf
    align := by
      rintro c R ⟨F,hf,l⟩ R' ⟨F',hf',l'⟩ x hx
      obtain ⟨f⟩ := (D.grid s past).C.align c F hf F' hf' x hx
      exact lift_reach (A := fun z => D.K z s) (fun z => D.isOpen z r) (stable D.toDepth)
        (fun z => Lifts.atLevel D.toDepth j onto z s) l l' f }

def liftedGrid (hp : Extension q) (s : ℝ≥0) (past : List ℝ≥0)
    (pairs : Covered D (r := r) s past) :
    letI := MulAction.compHom T q
    Grid E T (fun x => level D.toDepth j x s) := by
  let _ := MulAction.compHom T q
  let old := D.grid s past
  have exists_lift : ∀ x, ∀ F ∈ old.C.offers (old.A.cell x),
      ∃ R : FlatModel (fun z => level D.toDepth j z s), FlatLift j (r ≤ s) F R := by
    intro x F hf
    obtain ⟨pu,pv⟩ := pairs _ _ hf
    exact lift_flat (A := fun z => D.K z s) (fun z => D.isOpen z r) (stable D.toDepth)
      (fun z => Lifts.atLevel D.toDepth j hp.onto z s) hp (fun z => level_open D.toDepth j hp z s)
      (old.C.contains _ _ hf (old.A.inside x)) pu pv
  exact {
    A := old.A
    C := liftedCover D j hp.onto s past
    constant := fun x y hy => level_constant D.toDepth j s (old.constant x y hy)
    rank := fun e x => old.rank (q e) x
    cells := fun e x y => old.cells (q e) x y
    cover := by
      intro x hx
      obtain ⟨F,hf⟩ := old.cover x hx
      obtain ⟨R,a⟩ := exists_lift x F hf
      exact ⟨R,F,hf,a⟩
    moves := by
      rintro e x R ⟨F,hf,a⟩
      obtain ⟨F',hf',u,v⟩ := old.moves (q e) x F hf
      obtain ⟨R',b⟩ := exists_lift _ F' hf'
      exact ⟨R',⟨F',hf',b⟩,a.pos.move b.pos (stable D.toDepth) u,a.neg.move b.neg (stable D.toDepth) v⟩ }

def liftedGeometry (hp : Extension q) (pairs : ∀ s past, Covered D (r := r) s past)
    (inside : ∀ s x z, ∀ y ∈ D.seg x z,
      Along (D.K x s ⊓ D.K y s) (D.K y s) (D.K z s ⊓ D.K y s)) :
    letI := MulAction.compHom T q
    Geometry E T := by
  let _ := MulAction.compHom T q
  exact {
    K := level D.toDepth j
    J := closedLevel D.toDepth j
    compact := level_compact D.toDepth j hp
    isOpen := level_open D.toDepth j hp
    fixes := fun x s _ he => D.fixes x s ((level_mem D.toDepth j _ _ _).mp he).1
    conj := level_move D.toDepth j
    weak := monotone_weak D.toDepth j
    strict := strict_iff D.toDepth j
    left := weak_plateau D.toDepth j
    basis := level_basis D.toDepth j hp
    nearby := level_near D.toDepth j
    across := level_across D.toDepth j
    alcove := D.alcove
    closed := D.closed
    meets := by
      intro x
      obtain ⟨g,hg⟩ := D.meets x
      obtain ⟨a,rfl⟩ := hp.onto g
      exact ⟨a,hg⟩
    seg := D.seg
    arcs := D.arcs
    singleton := D.singleton
    along := fun s x z _ y hy => along_level D.toDepth j hp.onto (inside s x z y hy)
    grid := fun s past => liftedGrid D j hp s past (pairs s past)
    refines := D.refines }

end CuspidalInduction.Cover
