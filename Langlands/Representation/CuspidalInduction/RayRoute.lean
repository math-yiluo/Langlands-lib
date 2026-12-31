import Langlands.Representation.CuspidalInduction.WallDirection
/-! A ray through the top strata. The initial point may be displaced
inside the same stratum to avoid intersections of two different walls. -/
noncomputable section
namespace CuspidalInduction.FlatModel
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] {T : Type v} {K : T → Subgroup G}
    {F : FlatModel K} {U Q : Subgroup G} {x : T}

structure Route (F : FlatModel K) (x : T) (U Q : Subgroup G) where
  pt : ℕ → T
  inside : ∀ i, pt i ∈ F.pts
  initial : K (pt 0) = K x
  step : ∀ i, F.Direction (inside i) (inside (i+1)) U Q
  normal : ℕ → Subgroup G
  opposite : ℕ → Subgroup G
  transverse : ∀ i, F.Direction (inside i) (inside (i+1)) (normal i) (opposite i)
  exhaust : ∀ g ∈ U, ∃ i, g ∈ K (pt i)

namespace Route
variable (D : F.Route x U Q)
variable [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    [∀ z, CompactSpace (K z)] {V : Type (max u uk)} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} (units : ∀ z, InvertibleProOrder κ (K z)) {smooth : IsSmooth π} {N : S κ F.L} (sn : N.IsIrreducible)
    [MulAction G T] {P : T → Module.End κ V}
    (he : Equivariant π P) (idem : ∀ z v, P z (P z v) = P z v)
    (fix : ∀ z, K z ≤ MulAction.stabilizer G z)
    (spread : F.Spread units smooth P N)

def Clear (P : T → Module.End κ V) : Prop :=
  ∀ i, OffWall P (D.pt i) (K (D.pt i)) (K (D.pt (i+1))) (D.normal i) (D.opposite i)

def trek (sn : N.IsIrreducible) (he : Equivariant π P) (idem : ∀ z v, P z (P z v) = P z v)
    (fix : ∀ z, K z ≤ MulAction.stabilizer G z)
    (spread : F.Spread units smooth P N) (geo : D.Clear P) : Travel π U where
  P i := localMean smooth (K (D.pt i)) U (units _)
  Q i := localMean smooth (K (D.pt i)) Q (units _)
  W i := (F.atPt _ (D.inside i)).part (units _) smooth N
  inc := monotone_nat_of_le_succ fun i => (D.step i).grow
  exhaust g hg := by
    obtain ⟨i,hi⟩ := D.exhaust g hg
    exact ⟨i,hg,hi⟩
  contained _ := inf_le_left
  back i := ((D.step i).across units smooth sn).source.onto
  forward i v h := (((D.step i).across units smooth sn).into v h).1
  injects i := by
    apply ((D.step i).across units smooth sn).travel he _ (fix (D.pt i))
      ⟨D.normal i,D.opposite i,(D.transverse i).across units smooth sn,geo i⟩
    intro w hw
    obtain ⟨v,rfl⟩ := spread _ (D.inside i) hw
    exact idem _ v

include sn he idem fix spread in
theorem jacquet (geo : D.Clear P) (hx : x ∈ F.pts)
    (nonzero : (F.atPt x hx).part (units _) smooth N ≠ ⊥) :
    let W := (F.atPt x hx).part (units _) smooth N ⊓ fixedVectors π (U ⊓ K x)
    W ≠ ⊥ ∧ Function.Injective ((Jacquet.mk π U).comp W.subtype) := by
  let A := D.trek units sn he idem fix spread geo
  let W := (F.atPt x hx).part (units _) smooth N ⊓ fixedVectors π (U ⊓ K x)
  have e : W = A.source := by
    change W = (F.atPt _ (D.inside 0)).part (units _) smooth N ⊓ fixedVectors π (U ⊓ K (D.pt 0))
    rw [F.same_part units smooth (D.inside 0) hx D.initial N sn,D.initial]
  change W ≠ ⊥ ∧ Function.Injective ((Jacquet.mk π U).comp W.subtype)
  rw [e]
  refine ⟨?_,A.jacquet_injective⟩
  have h : (F.atPt _ (D.inside 0)).part (units _) smooth N ≠ ⊥ := by
    rwa [F.same_part units smooth (D.inside 0) hx D.initial N sn]
  obtain ⟨v,hv,hu,nz⟩ := ((D.step 0).across units smooth sn).source.nonzero h
  intro eq
  have hit : v ∈ A.source := ⟨hv,hu⟩
  rw [eq] at hit
  exact nz ((Submodule.mem_bot κ).mp hit)

include sn he idem fix spread in
theorem not_cuspidal (geo : D.Clear P) (hx : x ∈ F.pts)
    (nonzero : (F.atPt x hx).part (units _) smooth N ≠ ⊥) :
    ¬Subsingleton (Jacquet.Coinvariants π U) := by
  intro vanishes
  obtain ⟨nz,inj⟩ := D.jacquet units sn he idem fix spread geo hx nonzero
  obtain ⟨v,hv,ne⟩ := (Submodule.ne_bot_iff _).mp nz
  let W := (F.atPt x hx).part (units _) smooth N ⊓ fixedVectors π (U ⊓ K x)
  have eq : (⟨v,hv⟩ : W) = 0 :=
    inj (Subsingleton.elim _ _)
  exact ne (congrArg Subtype.val eq)

end Route
end CuspidalInduction.FlatModel
