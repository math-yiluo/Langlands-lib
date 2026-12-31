import Langlands.Representation.CuspidalInduction.CompactEquiv
/-! Transport the incident data using equivariance on just the current
filtration groups. The group used by Factors.natural is exactly K x s. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w w' a d a' d'
variable {G : Type u} [Group G] {V : Type w} [AddCommGroup V] [Module κ V]
    {W : Type w'} [AddCommGroup W] [Module κ W]
    {π : Representation κ G V} {σ : Representation κ G W}

namespace CutStep
variable [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {X : Type a} {I : Type d} {Y : Type a'} {J : Type d'} {b : ℝ≥0}
    (A : CutStep π T X I b) (B : CutStep σ T Y J b)

/-- Morphism over the same space. A subdivision may use many copies of
a given term. The matching is only required on the incident germs. -/
structure CompactMatches (a : V ≃ₗ[κ] W) : Prop where
  equiv : ∀ x s, ∀ g ∈ A.K x s, ∀ v, a (π g v) = σ g (a v)
  K : A.K = B.K
  old : ∀ x v, a (A.old x v) = B.old x (a v)
  regions : ∀ x (i : A.incident x), ∃ j : B.incident x,
    A.U i.val = B.U j.val ∧ A.Q i.val = B.Q j.val ∧
      (A.region (A.top i.val) ∩ B.region (B.top j.val)).Nonempty

namespace CompactMatches
variable {A B} {a : V ≃ₗ[κ] W} (H : A.CompactMatches B a)

include H in
theorem sends (x : T) (s : ℝ≥0) : A.value x s ≤ (B.value x s).comap a.toLinearMap := by
  apply iSup_le
  intro i
  obtain ⟨j,u,q,t,ht,ht'⟩ := H.regions x i
  have k := H.K
  refine le_trans ((A.pair x s i.val).natural (B.pair x s j.val)
    (congrFun (congrFun k x) s) ?_ ?_ a.toLinearMap (H.equiv x s)
    (Z := (B.R (B.top j.val)).range) ?_) ?_
  · change A.U i.val ⊓ A.K x s = B.U j.val ⊓ B.K x s
    rw [u,k]
  · change A.Q i.val ⊓ A.K x s = B.Q j.val ⊓ B.K x s
    rw [q,k]
  · rintro _ ⟨v,rfl⟩
    have e := H.old t v
    rw [A.constant _ t ht,B.constant _ t ht'] at e
    exact ⟨a v,e.symm⟩
  · apply Submodule.comap_mono
    exact le_iSup (fun m : B.incident x =>
      (B.pair x s m.val).spaceOn (B.R (B.top m.val)).range) j

include H in
theorem nonzero {x : T} {s : ℝ≥0} (h : A.value x s ≠ ⊥) : B.value x s ≠ ⊥ := by
  intro e
  apply h
  apply bot_unique
  intro v hv
  have he : a v ∈ B.value x s := H.sends x s hv
  rw [e,Submodule.mem_bot] at he
  exact (Submodule.mem_bot κ).mpr (a.map_eq_zero_iff.mp he)

include H in
theorem levels_le : A.levels ⊆ B.levels := by
  rintro s ⟨hs,x,hx⟩
  exact ⟨hs,x,H.nonzero hx⟩

include H in
theorem first_eq (rev : B.CompactMatches A a.symm) : A.first = B.first :=
  congrArg sInf (Set.Subset.antisymm H.levels_le rev.levels_le)

include H in
theorem commute [T2Space G] [TotallyDisconnectedSpace G] (rev : B.CompactMatches A a.symm)
    {s : ℝ≥0} (hs : s < b) (x : T) (v : V) :
    a (A.purified hs x v) = B.purified hs x (a v) := by
  have carr : Carries (π.comp (A.K x s).subtype) (σ.comp (B.K x s).subtype) a :=
    ⟨fun g => ⟨⟨g.val,by rw [← H.K];exact g.property⟩,H.equiv x s g.val g.property⟩,
     fun g => ⟨⟨g.val,by rw [H.K];exact g.property⟩,H.equiv x s g.val (by rw [H.K]; exact g.property)⟩⟩
  apply carr.transport (A.central_new hs x) (B.central_new hs x)
  · rw [A.image_new,B.image_new]
    exact fun _ hv => H.sends x s hv
  rw [A.image_new,B.image_new]
  exact fun _ hv => rev.sends x s hv

end CompactMatches
end CutStep
end CuspidalInduction
