import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Compact.OrbitMeanTranslation
import Langlands.Representation.Compact.CompactGroupSmoothRepresentationProof
import Langlands.Representation.Compact.LocallyFiniteIsotypicProjection

/-! # Subgroup averages on smooth compact representations -/

noncomputable section

namespace Langlands.Parahoric

open CategoryTheory Compact

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (N : SmoothRep.{0,u,v} ℂ G) (A B : Subgroup G)

theorem finiteOrbit (x : N) : Finite (orbit (N.representation.comp A.subtype) x) := by
  have h := finite_orbit_of_smooth N.representation N.isSmooth ⊤ isCompact_univ x
  apply Set.finite_coe_iff.mpr
  apply (Set.finite_coe_iff.mp h).subset
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a.val, Subgroup.mem_top _⟩, rfl⟩

/-- The normalized average of a subgroup, computed on finite orbits. -/
def avg : Module.End ℂ N where
  toFun := orbitMean (N.representation.comp A.subtype)
  map_add' x y := by
    let := finiteOrbit N A x
    let := finiteOrbit N A y
    let := finiteOrbit N A (x + y)
    exact orbitMean_add _ x y
  map_smul' c x := by
    let := finiteOrbit N A x
    let := finiteOrbit N A (c • x)
    exact orbitMean_smul _ c x

theorem avg_fixed {g : G} (hg : g ∈ A) (x : N) :
    N.representation g (avg N A x) = avg N A x := by
  let := finiteOrbit N A x
  exact orbitMean_invariant (N.representation.comp A.subtype) x ⟨g, hg⟩

theorem avg_apply {g : G} (hg : g ∈ A) (x : N) :
    avg N A (N.representation g x) = avg N A x :=
  orbitMean_apply (N.representation.comp A.subtype) ⟨g, hg⟩ x

theorem avg_id {x : N} (hx : ∀ g ∈ A, N.representation g x = x) : avg N A x = x := by
  let := finiteOrbit N A x
  exact orbitMean_id (N.representation.comp A.subtype) x fun g => hx _ g.property

@[simp] theorem avg_avg (x : N) : avg N A (avg N A x) = avg N A x :=
  avg_id N A fun _ hg => avg_fixed N A hg x

theorem avg_range : LinearMap.range (avg N A) = fixedVectors N.representation A := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    exact avg_fixed N A g.property y
  · intro hx
    exact ⟨x, avg_id N A fun g hg => hx ⟨g,hg⟩⟩

variable {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- A linear test constant on the orbit takes the same value at its mean. -/
theorem map_avg_const (f : N →ₗ[ℂ] W) (x : N) (y : W)
    (h : ∀ g ∈ A, f (N.representation g x) = y) : f (avg N A x) = y := by
  classical
  let D := orbit (N.representation.comp A.subtype) x
  let : Fintype D := @Fintype.ofFinite D (finiteOrbit N A x)
  have hc : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' (d : D) : f d.val = y := by
    obtain ⟨g,hg⟩ := d.property
    rw [← hg]
    exact h g g.property
  change f (orbitMean (N.representation.comp A.subtype) x) = y
  rw [orbitMean_eq_finiteMean]
  change f ((Fintype.card D : ℂ)⁻¹ • ∑ d : D, d.val) = y
  simp only [map_smul, map_sum, h', Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The finite formula uses the order of the whole subgroup. -/
theorem avg_finite [Fintype A] (x : N) :
    avg N A x = (Fintype.card A : ℂ)⁻¹ • ∑ g : A, N.representation g.val x := by
  classical
  let D := orbit (N.representation.comp A.subtype) x
  let : Fintype D := @Fintype.ofFinite D (finiteOrbit N A x)
  let q : A →[A] D :=
    { toFun := fun g => ⟨N.representation g.val x, g, rfl⟩
      map_smul' := fun a g => Subtype.ext (by
        change N.representation (a.val * g.val) x = N.representation a.val (N.representation g.val x)
        rw [map_mul]; rfl) }
  change orbitMean (N.representation.comp A.subtype) x = _
  rw [orbitMean_eq_finiteMean]
  exact (finiteMean_comp q (fun d => d.val)).symm

variable {N} {N' : SmoothRep.{0,u,w} ℂ G}

theorem avg_natural (f : N.representation.IntertwiningMap N'.representation) (x : N) :
    f (avg N A x) = avg N' A (f x) := by
  let := finiteOrbit N A x
  let := finiteOrbit N' A (f x)
  exact orbitMean_map (N.representation.comp A.subtype) (N'.representation.comp A.subtype)
    f.toLinearMap (fun g y => f.isIntertwining _ _ _ y) x

variable (N)

/-- A normalizer element commutes with the average. -/
theorem avg_normalizer {g : G} (hg : g ∈ Subgroup.normalizer (A : Set G)) (x : N) :
    avg N A (N.representation g x) = N.representation g (avg N A x) := by
  have h₁ := map_avg_const N A ((avg N A).comp (N.representation g)) x
    (avg N A (N.representation g x)) (by
      intro a ha
      change avg N A (N.representation g (N.representation a x)) = _
      have hga := (Subgroup.mem_normalizer_iff.mp hg a).mp ha
      simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] using
        avg_apply N A hga (N.representation g x))
  refine h₁.symm.trans (avg_id N A ?_)
  intro a ha
  have hga := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) a).mp ha
  have h := congrArg (N.representation g) (avg_fixed N A hga x)
  simpa only [← Module.End.mul_apply, ← map_mul, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using h

theorem avg_of_le {A B : Subgroup G} (h : B ≤ A) (x : N) :
    avg N A (avg N B x) = avg N A x :=
  map_avg_const N B (avg N A) x _ fun _ hg => avg_apply N A (h hg) x

theorem avg_of_le' {A B : Subgroup G} (h : B ≤ A) (x : N) :
    avg N B (avg N A x) = avg N A x :=
  avg_id N B fun _ hg => avg_fixed N A (h hg) x

/-- Inserting a subgroup between a left and a right average, when all its
members factor in the indicated order. -/
theorem avg_insert (C : Subgroup G)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (x : N) :
    avg N A (avg N C (avg N B x)) = avg N A (avg N B x) := by
  apply map_avg_const
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := h g hg
  rw [map_mul, Module.End.mul_apply, avg_fixed N B hb, avg_apply N A ha]

/-- Products that are subgroups. No uniqueness of factorization is needed. -/
theorem avg_product (C : Subgroup G) (ha : A ≤ C) (hb : B ≤ C)
    (h : ∀ g ∈ C, ∃ a ∈ A, ∃ b ∈ B, a * b = g) (x : N) :
    avg N A (avg N B x) = avg N C x := by
  rw [← avg_insert N A B C h x, avg_of_le N hb, avg_of_le' N ha]

/-- Naturality across different groups when the subgroups correspond under
an epimorphism or an embedding. -/
theorem avg_transport {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] (M : SmoothRep ℂ H) (D : Subgroup H) (q : G →* H)
    (hq : A.map q = D) (f : N →ₗ[ℂ] M)
    (hf : ∀ g x, f (N.representation g x) = M.representation (q g) (f x)) (x : N) :
    f (avg N A x) = avg M D (f x) := by
  subst D
  have h := map_avg_const N A ((avg M (A.map q)).comp f) x
    (avg M (A.map q) (f x)) (by
      intro g hg
      rw [LinearMap.comp_apply, hf, avg_apply M _ (Subgroup.mem_map_of_mem q hg)])
  refine Eq.trans (avg_id M (A.map q) ?_).symm h
  rintro _ ⟨g, hg, rfl⟩
  rw [← hf, avg_fixed N A hg]

private theorem inner_avg (b : InvariantPositiveForm N.representation) (x y : N)
    (hx : ∀ g ∈ A, N.representation g x = x) :
    b.inner x (avg N A y) = b.inner x y := by
  let : InnerProductSpace.Core ℂ N := b.toInnerProductCore
  let f : N →ₗ[ℂ] ℂ :=
    { toFun := b.inner x
      map_add' := fun u v => InnerProductSpace.Core.inner_add_right (𝕜 := ℂ) x u v
      map_smul' := fun _ u => InnerProductSpace.Core.inner_smul_right (𝕜 := ℂ) x u }
  apply map_avg_const N A f y
  intro g hg
  have h := b.invariant g x y
  rw [hx g hg] at h
  exact h

/-- The second projection is injective on the image of the ordered product.
The proof uses positivity, without interchanging the projections. -/
theorem avg_injective_on_product [T2Space G] [TotallyDisconnectedSpace G]
    (x : N) (hx : x ∈ LinearMap.range ((avg N A).comp (avg N B)))
    (h : avg N B x = 0) : x = 0 := by
  obtain ⟨b⟩ := (Renard.CompactRepresentation.compactGroupSmoothRepresentation G N).2.2.2
  obtain ⟨y,hy⟩ := hx
  change avg N A (avg N B y) = x at hy
  have h₁ := inner_avg N A b x (avg N B y) (by
    intro g hg
    rw [← hy, avg_fixed N A hg])
  have h₂ := inner_avg N B b (avg N B y) x (fun _ hg => avg_fixed N B hg y)
  rw [hy] at h₁
  rw [h] at h₂
  apply b.definite
  rw [h₁, ← b.conj_inner_symm, ← h₂]
  let : InnerProductSpace.Core ℂ N := b.toInnerProductCore
  have hz : b.inner (avg N B y) 0 = 0 :=
    InnerProductSpace.Core.inner_zero_right (𝕜 := ℂ) _
  rw [hz, map_zero]

end Langlands.Parahoric
