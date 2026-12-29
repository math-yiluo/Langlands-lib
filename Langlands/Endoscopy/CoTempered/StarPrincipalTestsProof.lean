import Langlands.Endoscopy.CoTempered.StarPrincipalTests

/-! # Twisted factors from principal matching on the two packet orbits: proof

`starPrincipalTests` proves `StarPrincipalTestsStatement` from
`MixedStableFixedStatement`. The unsigned packet vectors at the two tempered
keys are fixed by the simultaneous determinant twist of the tests, both
endpoints satisfy `MixedStable.FixedEndpoint`, and the intertwiner supplied by
`MixedStableFixedStatement` is restricted to the span of the two Jacquet orbits. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet StarTableTests
open scoped Classical
universe t v k i g r o a w z b
namespace StarPrincipalTests
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {U : Type z} [AddCommGroup U] [Module ℂ U]
    {F : Module.End ℕ (TableIrr B →₀ ℕ)} {J : Module.End ℂ U}

/-- The unsigned packet vector at a key in scope is fixed by the simultaneous
determinant twist of the tests: for a full even orthogonal group the twist
agrees on irreducibles with the twist of `EvenAction`, whose occurrence
permutation reindexes the sum; for every other group the twist is trivial. -/
private theorem fixed (A : MixedStable.Tests.{t,v,k,i,g,r,o,z,b} B F J) (x : Key K)
    (hx : A.scope (B.P x).group) (ha : B.EvenAction x) :
    (vec B x).mapDomain (MixedStable.change A.δ) = vec B x := by
  let H := (B.P x).group
  have hi := (A.independent H hx).injective
  have perm : ∃ e : Equiv.Perm (B.packet x).Occ, ∀ j,
      (A.δ H).twist ((B.packet x).label j) = (B.packet x).label (e j) := by
    by_cases he : B.C.kind H = .evenO
    · obtain ⟨_,d,_,_,⟨act⟩⟩ := ha he
      refine ⟨act.perm,fun j => ?_⟩
      rw [act.label]
      apply hi
      funext f
      obtain ⟨f₀,f₁,h₀,h₁,add⟩ := (A.split H hx).split 0 f
      rw [add,add (d.twist _),(A.δ H).trace _ _ _ h₀,(A.δ H).trace _ _ _ h₁,
        d.trace _ _ _ h₀,d.trace _ _ _ h₁]
    · refine ⟨Equiv.refl _,fun j => ?_⟩
      apply hi
      funext f
      have h₀ : B.S.OnComponent 0 f := by
        intro z hz
        exact (hz (ite_eq_left (B.S.connected H he z))).elim
      rw [(A.δ H).trace _ _ _ h₀, AddChar.map_zero_eq_one, one_mul]
      rfl
  obtain ⟨e,he⟩ := perm
  rw [vec,packet,Finsupp.mapDomain_finsetSum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (Equiv.sum_comp e
    (fun j => Finsupp.single (tableFiber B H ((B.packet x).label j)) (1 : ℂ)))
  intro j _
  rw [Finsupp.mapDomain_single]
  exact congrArg (fun π => Finsupp.single (tableFiber B H π) (1 : ℂ)) (he j)

/-- A matched tempered key within the degree bound is a fixed endpoint. -/
private theorem endpoint (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V))
    (ht : L.ComponentTemperedInput G) {F : Module.End ℕ (TableIrr (L.table K) →₀ ℕ)}
    (A : MixedStable.Tests.{t,v,k,i,g,r,o,z,b} (L.table K) F J)
    (x : Key K) (hx : x.G.degree ≤ G.degree) (tx : x.G.Tempered x.ψ)
    (act : (L.table K).EvenAction x) (u : U) (m : Matches A (L.transfer K) x u) :
    MixedStable.FixedEndpoint A (L.transfer K) x u := by
  obtain ⟨H,rfl,φ⟩ := x
  have hc := (ht H hx φ tx).1
  exact ⟨m.allowed,fixed A _ m.allowed act,PacketTable.sArthur_eq_zero hc.1.1 tx,
    hc.2.1,m.inside,m.source,m.outside⟩

/-- The span of the two orbits contains both packet vectors, is invariant, and is
contained in every invariant submodule containing both packet vectors. -/
private theorem generated (B : PacketTable.{t,v,k,i,g,r,o} K)
    (F : Module.End ℕ (TableIrr B →₀ ℕ)) (x y : Key K) :
    vec B x ∈ orbit B F x y ∧ vec B y ∈ orbit B F x y ∧
    (∀ u ∈ orbit B F x y, complexEnd F u ∈ orbit B F x y) ∧
    ∀ S : Submodule ℂ (TableIrr B →₀ ℂ), (∀ u ∈ S, complexEnd F u ∈ S) →
      vec B x ∈ S → vec B y ∈ S → orbit B F x y ≤ S := by
  refine ⟨Submodule.subset_span ⟨0,Or.inl (by simp)⟩,Submodule.subset_span ⟨0,Or.inr (by simp)⟩,?_,?_⟩
  · intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n,hn⟩ := hv
      apply Submodule.subset_span
      refine ⟨n+1,?_⟩
      rcases hn with rfl | rfl
      · exact Or.inl (by rw [pow_succ',Module.End.mul_apply])
      · exact Or.inr (by rw [pow_succ',Module.End.mul_apply])
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h
  · intro S hs hx hy
    have power (u) (h : u ∈ S) (n : ℕ) : (complexEnd F ^ n) u ∈ S := by
      induction n with
      | zero => simpa using h
      | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact hs _ ih
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl | rfl⟩
    · exact power _ hx n
    · exact power _ hy n

end StarPrincipalTests
open StarPrincipalTests

theorem starPrincipalTests : StarPrincipalTestsStatement.{t,v,k,i,g,r,o,a,w,z,b} := by
  intro lemmaFixed V _ _ L G K ht B act W _ M jac x y ρ d hx hy tx ty same C
  obtain ⟨S,hs,T,hi,hc,ends⟩ := lemmaFixed C.tests
  obtain ⟨sx,ex⟩ := ends _ _ _ (endpoint L G ht C.tests x hx tx (act _ hx tx) _ C.source)
  obtain ⟨sy,ey⟩ := ends _ _ _ (endpoint L G ht C.tests y hy ty (act _ hy ty) _ C.target)
  obtain ⟨ox,oy,ho,least⟩ := generated B (jac ρ d) x y
  let inc := Submodule.inclusion (least S hs sx sy)
  let A : StableSubspace.{z,max (r+1) g v} (jac ρ d) := {
    stable := orbit B (jac ρ d) x y
    invariant := ho
    W := C.U
    K := C.J
    T := T.comp inc
    injective := hi.comp (Submodule.inclusion_injective _)
    commutes := fun u => hc (inc u) }
  have top : divided A.K (Finset.univ.filter fun j => M.label x j = (ρ,d)).card
      (A.T ⟨_,ox⟩) = C.ε • A.T ⟨_,oy⟩ := by
    change divided C.J _ (T ⟨_,sx⟩) = C.ε • T ⟨_,sy⟩
    rw [ex,ey]
    exact C.top
  have above : divided A.K ((Finset.univ.filter fun j => M.label x j = (ρ,d)).card+1)
      (A.T ⟨_,ox⟩) = 0 := by
    change divided C.J _ (T ⟨_,sx⟩) = 0
    rw [ex]
    exact C.above
  exact ⟨⟨x,y,tx,ty,hx,hy,same,ρ,d,_,rfl,A,ox,oy,C.ε,C.sign,top,above⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Langlands.Endoscopy.CoTempered
