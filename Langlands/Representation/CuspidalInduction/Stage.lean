import Langlands.Representation.CuspidalInduction.Geometry
/-! Invariant of the recursion at a given current level and list of
earlier cuts. Propagation is required only in positive dimension. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type (max u uk)} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {D : Geometry G T} {b : ℝ≥0} {l : List ℝ≥0}

structure Stage (D : Geometry G T) (π : Representation κ G V) (b : ℝ≥0) (l : List ℝ≥0) where
  units : D.InvertibleLevels κ
  smooth : IsSmooth π
  P : T → Module.End κ V
  live : (Function.support P).Nonempty
  consistent : Consistent (D.grid b l).A.face D.seg P
  equiv : Equivariant π P
  finite : ∀ x, FiniteDimensional κ (P x).range
  central : ∀ x, Central (π.comp (D.K x b).subtype) (P x)
  spreads : 0 < (D.grid b l).A.dim (Function.support P) →
    (D.grid b l).C.Propagates (fun z => units z b) smooth P ((D.grid b l).A.top (Function.support P))

namespace Stage
variable (F : Stage D π b l)

def dim := (D.grid b l).A.dim (Function.support F.P)
def top := (D.grid b l).A.top (Function.support F.P)

theorem constant {x y : T} (h : y ∈ (D.grid b l).A.cell x) : F.P y = F.P x := by
  have k : x ∈ (D.grid b l).A.cell y := by rw [(D.grid b l).A.same h];exact (D.grid b l).A.inside _
  apply LinearMap.ext
  intro v
  exact ((F.consistent.nest x y (subset_closure k) v).1).symm.trans
    (F.consistent.nest y x (subset_closure h) v).2

theorem saturated : (D.grid b l).A.Saturated (Function.support F.P) := by
  intro x hx y hy e
  exact hx ((F.constant hy).symm.trans e)

theorem live_translate {x : T} (h : F.P x ≠ 0) (g : G) : F.P (g • x) ≠ 0 := by
  intro he
  apply h
  apply LinearMap.ext
  intro v
  by_contra nz
  exact translate_ne (ρ := π) nz g ((F.equiv g x v).symm.trans (by rw [he];rfl))

theorem zero_dim (zero : F.dim = 0) : LocallyFiniteSupport F.P :=
  (D.grid b l).A.discrete zero


theorem no_positive {proper : Set (Subgroup G)}
    (cus : ∀ U ∈ proper, Subsingleton (Jacquet.Coinvariants π U))
    (exit : (D.grid b l).C.Exits F.top D.seg (Function.support F.P) proper) :
    F.dim = 0 := by
  by_contra hn
  have vanish := (D.grid b l).C.zero_on_top (fun z => F.units z b) F.smooth (F.spreads (Nat.pos_of_ne_zero hn))
    F.consistent F.equiv F.central (fun z => D.fixes z b) exit cus
  obtain ⟨c,hc,x,hx,ne⟩ := (D.grid b l).A.high_cell _ F.live
  exact ne (vanish c hc x hx)

def initial (D : Geometry G T) (units : D.InvertibleLevels κ) (smooth : IsSmooth π)
    (minimum : IsLeast (depths π D.K) (depth π D.K))
    (adm : ∀ x, FiniteDimensional κ (fixedVectors π (D.K x (depth π D.K)))) :
    Stage D π (depth π D.K) [] where
  units := units
  smooth := smooth
  P x := (D.groupAt units (depth π D.K) x).avg smooth
  live := initial_nonzero (D.groupAt units (depth π D.K)) smooth (fun _ => rfl) minimum
  consistent := consistent_averages _ smooth (fun _ _ => D.nested _ [])
    D.singleton (D.along _)
  equiv := equivariant_averages _ smooth (fun g x => D.conjugates g x _)
  finite x := by rw [CompactOpenData.image]; exact adm x
  central x := averaging_central smooth (D.groupAt units (depth π D.K) x)
  spreads := by
    intro pos
    apply FlatCover.initial smooth
    · rintro _ ⟨x,_,eq,rfl⟩
      apply (D.grid _ []).cover
      exact eq.symm ▸ pos
    exact fun x => CompactOpenData.image _ _

theorem initial_image (D : Geometry G T) (units : D.InvertibleLevels κ) (smooth : IsSmooth π)
    (minimum : IsLeast (depths π D.K) (depth π D.K))
    (adm : ∀ x, FiniteDimensional κ (fixedVectors π (D.K x (depth π D.K)))) (x : T) :
    ((initial D units smooth minimum adm).P x).range = fixedVectors π (D.K x (depth π D.K)) :=
  (D.groupAt units (depth π D.K) x).image smooth

end Stage
end CuspidalInduction
