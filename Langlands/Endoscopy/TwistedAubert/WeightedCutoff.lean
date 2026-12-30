import Langlands.Endoscopy.TwistedAubert.OrbitPatches
import Langlands.Endoscopy.TwistedAubert.CoarseCutoff

/-! # Simultaneous weighted cutoffs on a fixed support orbit -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.OrbitExchange
open Geometric Induction Filter
open scoped Classical

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    {P Q M H : Subgroup G} {k : ℕ} {s : OrderedDoubleCosets P Q k} {i : Fin k}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ P V} {e : W ≃ₗ[ℂ] SmoothFunctions P σ}
    {T : Module.End ℂ W} {θ : G ≃ₜ* G}

/-- The two inverse images of the coarse orbit are the same fine orbit.
The patches use a compact subgroup open in the right parabolic. -/
structure FixedOrbit (s : OrderedDoubleCosets P Q k) (i : Fin k) (M H : Subgroup G)
    (θ : G ≃ₜ* G) : Prop where
  closedP : IsClosed (P : Set G)
  closedQ : IsClosed (Q : Set G)
  closedM : IsClosed (M : Set G)
  compactH : IsCompact (H : Set G)
  openH : IsOpen (Q.subtype ⁻¹' (H : Set G))
  le : H ≤ Q
  twist : ∀ h ∈ H, θ h ∈ H
  ordinary : ∀ a, quotientMap P a ∈ cosetOrbit P Q (s.representative i) ↔
    quotientMap M a ∈ cosetOrbit M Q (s.representative i)
  twisted : ∀ a, quotientMap P a ∈ cosetOrbit P Q (s.representative i) ↔
    quotientMap M (θ a) ∈ cosetOrbit M Q (s.representative i)

namespace Coarse
variable [LocallyCompactSpace G] [SigmaCompactSpace G] [CompactSpace (LeftQuotient P)]
    (D : Coarse M σ e T θ) (F : FixedOrbit s i M H θ)

include D F

private theorem one_patch (q : Q) (x : W) :
    let A := patch M H ((s.representative i)⁻¹ * q.val)
    ∃ z : W, Step s σ e i.succ z ∧ Step s σ e i.succ (T z) ∧
      ∀ a, quotientMap P a ∈ cosetOrbit P Q (s.representative i) →
        eval P σ (e z) a = (if patch M H (θ a) = A then eval P σ (e x) a else 0) ∧
        eval P σ (e (T z)) a = (if patch M H a = A then eval P σ (e (T x)) a else 0) := by
  let b := (s.representative i)⁻¹ * q.val
  let A := patch M H b
  have ha : A ⊆ cosetOrbit M Q (s.representative i) := patch_subset_orbit M F.le _ q
  obtain ⟨K,hK,hd,hk⟩ := avoid_patch s i F.closedP F.closedQ F.openH
    (MonoidHom.id G) continuous_id (M := M) (fun _ h => D.le h) (fun _ h => h) b
    (fun g h => (F.ordinary g).mpr (ha h))
  obtain ⟨L,hL,hd',hl⟩ := avoid_patch s i F.closedP F.closedQ F.openH
    θ.toMonoidHom θ.continuous D.map F.twist b (fun g h => (F.twisted g).mpr (ha h))
  obtain ⟨C,hC,h₁,h₂⟩ := separate F.closedM (patch_compact F.compactH M b)
    (hK.union hL) (Disjoint.union_right hd hd')
  obtain ⟨z,hz,ht⟩ := D.cutoff C hC x
  refine ⟨z,?_,?_,?_⟩
  · intro a h
    rw [hz] at h
    have hm : quotientMap M (θ a) ∈ C := by by_contra hn; exact h (ite_eq_right hn)
    exact (hl a (fun hn => h₂ hm (Or.inr hn))).1
  · intro a h
    rw [ht] at h
    have hm : quotientMap M a ∈ C := by by_contra hn; exact h (ite_eq_right hn)
    exact (hk a (fun hn => h₂ hm (Or.inl hn))).1
  · intro a h
    have he (g : G) (hg : quotientMap M g ∈ C → quotientMap M g ∈ A) :
        quotientMap M g ∈ C ↔ patch M H g = A := by
      refine ⟨fun t => patch_eq_of_mem (hg t),fun t => h₁ ?_⟩
      change quotientMap M g ∈ A
      rw [← t]
      exact mem_patch _ _ _
    rw [hz,ht,he (θ a) (fun t => (hl a (fun hn => h₂ t (Or.inr hn))).2 h),
      he a (fun t => (hk a (fun hn => h₂ t (Or.inl hn))).2 h)]
    exact ⟨rfl,rfl⟩

private theorem patch_sum (c : Set (LeftQuotient M) → ℂ) (x : W)
    (S : Finset (Set (LeftQuotient M)))
    (hs : ∀ A ∈ S, ∃ q : Q, A = patch M H ((s.representative i)⁻¹ * q.val)) :
    ∃ z : W, Step s σ e i.succ z ∧ Step s σ e i.succ (T z) ∧
      ∀ a, quotientMap P a ∈ cosetOrbit P Q (s.representative i) →
        eval P σ (e z) a =
          (if patch M H (θ a) ∈ S then c (patch M H (θ a)) • eval P σ (e x) a else 0) ∧
        eval P σ (e (T z)) a =
          (if patch M H a ∈ S then c (patch M H a) • eval P σ (e (T x)) a else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,?_,?_⟩
    · intro a h; rw [map_zero] at h; exact (h rfl).elim
    · intro a h; rw [map_zero,map_zero] at h; exact (h rfl).elim
    · intro a _; simp only [map_zero, Finset.notMem_empty, ite_false]; exact ⟨rfl,rfl⟩
  | @insert A S hA ih =>
    obtain ⟨y,hy,hty,ey⟩ := ih (fun B h => hs B (Finset.mem_insert_of_mem h))
    obtain ⟨q,hq⟩ := hs A (Finset.mem_insert_self _ _)
    obtain ⟨z,hz,htz,ez⟩ := D.one_patch F q x
    have aux (y z : W) (hy : Step s σ e i.succ y) (hz : Step s σ e i.succ z) :
        Step s σ e i.succ (y + c A • z) := by
      intro a ha
      by_contra h
      rw [map_add,map_smul] at ha
      change eval P σ (e y) a + c A • eval P σ (e z) a ≠ 0 at ha
      exact ha (by rw [not_ne_iff.mp (mt (hy a) h),not_ne_iff.mp (mt (hz a) h),smul_zero,add_zero])
    refine ⟨y + c A • z,aux _ _ hy hz,by rw [map_add,map_smul]; exact aux _ _ hty htz,?_⟩
    intro a h
    have calc_sum (B : Set (LeftQuotient M)) (v : V) :
        (if B ∈ S then c B • v else 0) + c A • (if B = A then v else 0) =
          if B ∈ insert A S then c B • v else 0 := by
      by_cases he : B = A
      · simp [he,hA]
      · simp [he]
    rw [map_add,map_smul,map_add,map_smul,map_add,map_smul]
    change eval P σ (e y) a + c A • eval P σ (e z) a = _ ∧
      eval P σ (e (T y)) a + c A • eval P σ (e (T z)) a = _
    rw [(ey a h).1,(ey a h).2,(ez a h).1,(ez a h).2,← hq]
    exact ⟨calc_sum _ _,calc_sum _ _⟩

/-- Truncate both sections inside the same upper step, prescribing the
weight on each patch of the new orbit. Each flag eventually survives. -/
theorem weighted_cutoffs (c : Set (LeftQuotient M) → ℂ) (x : W) :
    ∃ (S : ℕ → Finset (Set (LeftQuotient M))) (z : ℕ → W),
      (∀ j, Step s σ e i.succ (z j) ∧ Step s σ e i.succ (T (z j))) ∧
      ∀ a, quotientMap P a ∈ cosetOrbit P Q (s.representative i) →
        (∀ᶠ j in atTop, patch M H (θ a) ∈ S j ∧ patch M H a ∈ S j) ∧
        ∀ j, eval P σ (e (z j)) a =
          (if patch M H (θ a) ∈ S j then c (patch M H (θ a)) • eval P σ (e x) a else 0) ∧
          eval P σ (e (T (z j))) a =
          (if patch M H a ∈ S j then c (patch M H a) • eval P σ (e (T x)) a else 0) := by
  obtain ⟨S,hS,hs⟩ := finite_patches F.closedQ F.openH M (s.representative i)
  choose z hz ht he using fun j => D.patch_sum F c x (S j) (hS j)
  exact ⟨S,z,fun j => ⟨hz j,ht j⟩,fun a h =>
    ⟨(hs _ ((F.twisted a).mp h)).and (hs _ ((F.ordinary a).mp h)),fun j => he j a h⟩⟩

end Coarse
end Langlands.Endoscopy.TwistedAubert.OrbitExchange
