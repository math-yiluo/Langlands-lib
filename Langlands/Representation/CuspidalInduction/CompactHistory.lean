import Langlands.Representation.CuspidalInduction.History

noncomputable section
namespace CuspidalInduction
open Langlands
open scoped NNReal
universe k u t w z
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type t} [TopologicalSpace T] [MulAction G T]
    {A : SmoothRep.{k,u,w} κ G} {B : SmoothRep.{k,u,z} κ G} {D : Geometry G T}


structure FinalHistory (D : Geometry G T) (A : SmoothRep.{k,u,w} κ G) where
  history : History D A
  refinement : Refinements A D.seg D.K
  agree : history.P = refinement.P

namespace FinalHistory

theorem exists_of_laws [Nonempty T] [ContinuousConstSMul G T]
    (ret : D.Retains) (units : D.InvertibleLevels κ) {proper : Set (Subgroup G)}
    (laws : Laws κ D proper) (irr : A.IsIrreducible)
    (cus : Cover.Vanishes A.representation proper) (adm : IsAdmissible A.representation) :
    Nonempty (FinalHistory D A) := by
  obtain ⟨H,R,e,_⟩ := History.exists_with ret units laws irr cus adm (fun _ => [])
  exact ⟨H,R,e⟩

variable (L : FinalHistory D A) (R : FinalHistory D B)

theorem last_parallel (ret : D.Retains) (a : CompactEquiv A.representation B.representation)
    (x : T) (v : A) :
    a.lin (L.refinement.last x v) = R.refinement.last x (a.lin v) := by
  have e := (L.history.parallel R.history ret a
    (max (L.refinement.dim 0) (R.refinement.dim 0))).2.2.2 x v
  rw [L.agree,R.agree,(L.refinement.stable (le_max_left _ _)).2,
    (R.refinement.stable (le_max_right _ _)).2] at e
  exact e

theorem compact_locus (ret : D.Retains) (a : CompactEquiv A.representation B.representation) :
    (fun p : T × Submodule κ A => (p.1,p.2.map a.lin.toLinearMap)) ''
      locus L.refinement.last = locus R.refinement.last := by
  let P := L.refinement.last
  let Q := R.refinement.last
  have commutes (x : T) (v : A) : a.lin (P x v) = Q x (a.lin v) := L.last_parallel R ret a x v
  have ran (x : T) : (LinearMap.range (P x)).map a.lin.toLinearMap =
      LinearMap.range (Q x) := by
    ext v
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨a.lin v,(commutes x v).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := a.lin.surjective u
      exact ⟨_,⟨v,rfl⟩,commutes x v⟩
  have nz (x : T) : P x ≠ 0 ↔ Q x ≠ 0 := by
    constructor
    · intro hp hq
      apply hp
      ext v
      apply a.lin.injective
      simp [commutes,hq]
    · intro hq hp
      apply hq
      ext u
      obtain ⟨v,rfl⟩ := a.lin.surjective u
      rw [← commutes x v, hp]
      exact map_zero _
  ext p
  constructor
  · rintro ⟨⟨x,W⟩,⟨hn,he⟩,rfl⟩
    change W = LinearMap.range (P x) at he
    exact ⟨(nz x).mp hn, he ▸ ran x⟩
  · rintro ⟨hn,he⟩
    refine ⟨(p.1,LinearMap.range (P p.1)),⟨(nz p.1).mpr hn,rfl⟩,?_⟩
    exact Prod.ext rfl ((ran p.1).trans he.symm)

end FinalHistory
end CuspidalInduction
