import Langlands.Representation.CuspidalInduction.FirstLevel
/-! Ordered means and purification commute with intertwiners and changes
of index when the incident radicals and old projections match. -/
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

theorem OrbitGroup.natural (A : OrbitGroup π) (B : OrbitGroup σ)
    (e : A.H = B.H) (f : V →ₗ[κ] W)
    (h : ∀ g ∈ A.H, ∀ w, f (π g w) = σ g (f w)) (v : V) :
    f (A.avg v) = B.avg (f v) := by
  have hv : f (A.avg v) ∈ fixedVectors σ B.H := by
    intro g
    change σ g.val (f (A.avg v)) = _
    have mem : g.val ∈ A.H := e.symm ▸ g.property
    rw [← h _ mem,A.left mem]
  rw [← B.id hv]
  apply A.test (B.avg.comp f)
  intro g hg
  rw [LinearMap.comp_apply,h g hg,B.right (e ▸ hg)]

theorem Factors.natural (D : Factors π) (F : Factors σ)
    (k : D.K = F.K) (u : D.U.H = F.U.H) (q : D.Q.H = F.Q.H)
    (f : V →ₗ[κ] W) (h : ∀ g ∈ D.K, ∀ w, f (π g w) = σ g (f w))
    {S : Submodule κ V} {Z : Submodule κ W} (l : S ≤ Z.comap f) :
    D.spaceOn S ≤ (F.spaceOn Z).comap f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,_,⟨x,hx,rfl⟩,rfl⟩
  change f (π g (D.U.avg (D.Q.avg x))) ∈ F.spaceOn Z
  rw [h g hg,D.U.natural F.U u f (fun _ hu => h _ (D.left hu)),
    D.Q.natural F.Q q f (fun _ hq => h _ (D.right hq))]
  exact hull.generate _ _ _ g (k ▸ hg) _ ⟨f x,l hx,rfl⟩

namespace CutStep
variable [TopologicalSpace G] [IsTopologicalGroup G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {X : Type a} {I : Type d} {Y : Type a'} {J : Type d'} {b : ℝ≥0}
    (A : CutStep π T X I b) (B : CutStep σ T Y J b)

/-- Morphism over the same space. A subdivision may use many copies of
a given term. The matching is only required on the incident germs. -/
structure Matches (a : V ≃ₗ[κ] W) : Prop where
  equiv : ∀ g v, a (π g v) = σ g (a v)
  K : A.K = B.K
  old : ∀ x v, a (A.old x v) = B.old x (a v)
  regions : ∀ x (i : A.incident x), ∃ j : B.incident x,
    A.U i.val = B.U j.val ∧ A.Q i.val = B.Q j.val ∧
      (A.region (A.top i.val) ∩ B.region (B.top j.val)).Nonempty

namespace Matches
variable {A B} {a : V ≃ₗ[κ] W} (H : A.Matches B a)

include H in
theorem sends (x : T) (s : ℝ≥0) : A.value x s ≤ (B.value x s).comap a.toLinearMap := by
  apply iSup_le
  intro i
  obtain ⟨j,u,q,t,ht,ht'⟩ := H.regions x i
  have k := H.K
  refine le_trans ((A.pair x s i.val).natural (B.pair x s j.val)
    (congrFun (congrFun k x) s) ?_ ?_ a.toLinearMap (fun g _ => H.equiv g)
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
theorem first_eq (rev : B.Matches A a.symm) : A.first = B.first :=
  congrArg sInf (Set.Subset.antisymm H.levels_le rev.levels_le)

include H in
theorem commute [T2Space G] [TotallyDisconnectedSpace G] (rev : B.Matches A a.symm)
    {s : ℝ≥0} (hs : s < b) (x : T) (v : V) :
    a (A.purified hs x v) = B.purified hs x (a v) := by
  have carr : Carries (π.comp (A.K x s).subtype) (σ.comp (B.K x s).subtype) a :=
    ⟨fun g => ⟨⟨g.val,by rw [← H.K];exact g.property⟩,H.equiv g.val⟩,
     fun g => ⟨⟨g.val,by rw [H.K];exact g.property⟩,H.equiv g.val⟩⟩
  apply carr.transport (A.central_new hs x) (B.central_new hs x)
  · rw [A.image_new,B.image_new]
    exact fun _ hv => H.sends x s hv
  rw [A.image_new,B.image_new]
  exact fun _ hv => rev.sends x s hv

end Matches
end CutStep
end CuspidalInduction
