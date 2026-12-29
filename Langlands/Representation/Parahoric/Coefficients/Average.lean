import Langlands.Representation.Parahoric.Functors
import Langlands.Representation.Compact.NormalizedAverage

/-! # Subgroup averages on smooth representations over a field -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

/-- Carriers in a universe containing the group and the coefficient field. -/
abbrev S (k : Type v) [Field k] (G : Type u) [Group G] [TopologicalSpace G] :=
  SmoothRep.{v,u,max u v} k G

variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem finiteOrbit (N : S k G) (x : N) : (Set.range fun g => N.representation g x).Finite := by
  have h := CharZero.finite_orbit_of_smooth N.representation N.isSmooth ⊤ isCompact_univ x
  apply (Set.finite_coe_iff.mp h).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨g, Subgroup.mem_top g⟩,rfl⟩

variable (hG : InvertibleProOrder k G) (N : S k G) (A B : Subgroup G)

/-- Average over the closure, which has the same orbits on every smooth module. -/
def avg : Module.End k N := normalizedAverage N.representation N.isSmooth A.topologicalClosure
  A.isClosed_topologicalClosure.isCompact (hG.subgroup _)

theorem avg_fixed {g : G} (hg : g ∈ A) (x : N) :
    N.representation g (avg hG N A x) = avg hG N A x :=
  normalizedAverage_fixed _ _ _ _ _ (A.le_topologicalClosure hg) x

theorem avg_apply {g : G} (hg : g ∈ A) (x : N) :
    avg hG N A (N.representation g x) = avg hG N A x :=
  normalizedAverage_apply _ _ _ _ _ (A.le_topologicalClosure hg) x

/-- A linear test constant on the subgroup orbit takes the same value at its mean. -/
theorem map_avg_const {W : Type*} [AddCommGroup W] [Module k W]
    (f : N →ₗ[k] W) (x : N) (y : W)
    (h : ∀ g ∈ A, f (N.representation g x) = y) : f (avg hG N A x) = y := by
  apply map_normalizedAverage_const
  intro g hg
  obtain ⟨J,hJ⟩ := N.isSmooth x
  have ho : IsOpen ((fun t => g⁻¹ * t) ⁻¹' (J : Set G)) :=
    J.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨t,ht,ha⟩ := mem_closure_iff.mp (show g ∈ closure (A : Set G) from hg) _ ho (by simp)
  have he : N.representation (g⁻¹ * t) x = x := hJ ⟨_,ht⟩
  have he' : N.representation t x = N.representation g x := by
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using
      congrArg (N.representation g) he
  rw [← he', h t ha]

/-- On closed subgroups this is the normalized average itself. -/
theorem avg_closed (hc : IsClosed (A : Set G)) :
    avg hG N A = normalizedAverage N.representation N.isSmooth A hc.isCompact (hG.subgroup A) := by
  have he : A.topologicalClosure = A := le_antisymm
    (A.topologicalClosure_minimal le_rfl hc) A.le_topologicalClosure
  unfold avg
  simp only [he]

theorem avg_finite [Fintype A] (x : N) :
    avg hG N A x = (Fintype.card A : k)⁻¹ • ∑ g : A, N.representation g.val x := by
  have hc : IsClosed (A : Set G) := Set.finite_coe_iff.mp (inferInstance : Finite A) |>.isClosed
  rw [avg_closed hG N A hc, normalizedAverage_finite]

theorem avg_id {x : N} (hx : ∀ g ∈ A, N.representation g x = x) : avg hG N A x = x :=
  map_avg_const hG N A LinearMap.id x x hx

@[simp] theorem avg_avg (x : N) : avg hG N A (avg hG N A x) = avg hG N A x :=
  avg_id hG N A fun _ hg => avg_fixed hG N A hg x

theorem avg_range : LinearMap.range (avg hG N A) = fixedVectors N.representation A := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    exact avg_fixed hG N A g.property y
  · intro hx
    exact ⟨x, avg_id hG N A fun g hg => hx ⟨g,hg⟩⟩

variable {N} {N' : S k G}

theorem avg_natural (f : N.representation.IntertwiningMap N'.representation) (x : N) :
    f (avg hG N A x) = avg hG N' A (f x) :=
  normalizedAverage_natural _ _ _ _ _ _ _ f x

variable (N)

/-- A normalizer element commutes with the average. -/
theorem avg_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (A : Set G)) (x : N) :
    avg hG N A (N.representation g x) = N.representation g (avg hG N A x) := by
  have h₁ := map_avg_const hG N A ((avg hG N A).comp (N.representation g)) x
    (avg hG N A (N.representation g x)) (by
      intro a ha
      change avg hG N A (N.representation g (N.representation a x)) = _
      have hga := (Subgroup.mem_normalizer_iff.mp hg a).mp ha
      simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] using
        avg_apply hG N A hga (N.representation g x))
  refine h₁.symm.trans (avg_id hG N A ?_)
  intro a ha
  have hga := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) a).mp ha
  have h := congrArg (N.representation g) (avg_fixed hG N A hga x)
  simpa only [← Module.End.mul_apply, ← map_mul, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using h

theorem avg_of_le {A B : Subgroup G} (h : B ≤ A) (x : N) :
    avg hG N A (avg hG N B x) = avg hG N A x :=
  map_avg_const hG N B (avg hG N A) x _ fun _ hg => avg_apply hG N A (h hg) x

theorem avg_of_le' {A B : Subgroup G} (h : B ≤ A) (x : N) :
    avg hG N B (avg hG N A x) = avg hG N A x :=
  avg_id hG N B fun _ hg => avg_fixed hG N A (h hg) x

/-- Inserting a subgroup between a left and a right average, when all its
members factor in the indicated order. -/
theorem avg_insert (C : Subgroup G)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (x : N) :
    avg hG N A (avg hG N C (avg hG N B x)) = avg hG N A (avg hG N B x) := by
  apply map_avg_const
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := h g hg
  rw [map_mul, Module.End.mul_apply, avg_fixed hG N B hb, avg_apply hG N A ha]

/-- Products that are subgroups. No uniqueness of factorization is needed. -/
theorem avg_product (C : Subgroup G) (ha : A ≤ C) (hb : B ≤ C)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (x : N) :
    avg hG N A (avg hG N B x) = avg hG N C x := by
  rw [← avg_insert hG N A B C h x, avg_of_le hG N hb, avg_of_le' hG N ha]

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- Naturality across different groups when the subgroups correspond under
an epimorphism or an embedding. -/
theorem avg_transport (hG : InvertibleProOrder k G) (hH : InvertibleProOrder k H)
    (N : S k G) (A : Subgroup G) (M : S k H) (D : Subgroup H) (q : G →* H)
    (hq : A.map q = D) (f : N →ₗ[k] M)
    (hf : ∀ g x, f (N.representation g x) = M.representation (q g) (f x)) (x : N) :
    f (avg hG N A x) = avg hH M D (f x) := by
  subst D
  have h := map_avg_const hG N A ((avg hH M (A.map q)).comp f) x
    (avg hH M (A.map q) (f x)) (by
      intro g hg
      rw [LinearMap.comp_apply, hf, avg_apply hH M _ (Subgroup.mem_map_of_mem q hg)])
  refine Eq.trans (avg_id hH M (A.map q) ?_).symm h
  rintro _ ⟨g, hg, rfl⟩
  rw [← hf, avg_fixed hG N A hg]

end Langlands.Parahoric.Coefficients
