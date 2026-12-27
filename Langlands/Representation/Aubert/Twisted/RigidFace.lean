import Langlands.Representation.Aubert.Twisted.FaceComponent
import Langlands.Group.TitsParabolicRigidity

/-! # Compatibility of the longest face from rigidity of standard parabolics -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open CategoryTheory
universe uI uG uW

namespace Langlands.Aubert.Twisted
open General General.FaceStage Jacquet.Localization CutComplex

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]
  {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G}

namespace FaceAction
open Finset

variable (E : Comparison C D) (f : FamilyTwist C.P C.M C.U) (g : FamilyTwist D.P D.M D.U)
    (L : LeviCompatibility E.Q E.N E.b g.θ f.θ)

omit [LinearOrder ι] in
include L in
private theorem conjugate_iff (s : Finset ι) (x : G) :
    E.n⁻¹ * x * E.n ∈ D.P (face E.e s) ↔
      E.n⁻¹ * g.θ x * E.n ∈ D.P (face E.e (s.map f.a.toEmbedding)) := by
  rw [E.parabolic, E.parabolic]
  constructor
  · rintro ⟨v,u,rfl⟩
    refine ⟨⟨f.θ v,(f.parabolic s v).mp v.property⟩,⟨g.θ u,(L.radical u).mp u.property⟩,?_⟩
    rw [map_mul, L.chart]
  · rintro ⟨v,u,h⟩
    obtain ⟨y,hy⟩ := f.θ.surjective v.val
    obtain ⟨z,hz⟩ := g.θ.surjective u.val
    have hv := (f.parabolic s y).mpr (hy.symm ▸ v.property)
    have hu := (L.radical z).mpr (hz.symm ▸ u.property)
    refine ⟨⟨y,hv⟩,⟨z,hu⟩,g.θ.injective ?_⟩
    change g.θ x = g.θ ((E.b y : G) * z)
    rw [map_mul, L.chart, hy, hz, h]

variable {W : Type uW} [Group W] {P N : Subgroup G} {q : N →* W} {S : Set W}
    (h : Group.IsTitsSystem P N q S) (base : ∀ s, P ≤ D.P s) (inj : Function.Injective D.P)

omit [LinearOrder ι] in
include L h base inj in
theorem conjugate_face (s : Finset ι) :
    (face E.e s).map g.a.toEmbedding = face E.e (s.map f.a.toEmbedding) ∧
    E.n⁻¹ * g.θ E.n ∈ D.P (face E.e (s.map f.a.toEmbedding)) := by
  let a := E.n⁻¹ * g.θ E.n
  let U := D.P ((face E.e s).map g.a.toEmbedding)
  let V := D.P (face E.e (s.map f.a.toEmbedding))
  have key (y : G) : a⁻¹ * y * a ∈ U ↔ y ∈ V := by
    obtain ⟨x,hx⟩ := g.θ.surjective (E.n * y * E.n⁻¹)
    have h₁ : a⁻¹ * y * a = g.θ (E.n⁻¹ * x * E.n) := by
      rw [map_mul, map_mul, map_inv, hx]
      unfold a
      group
    have h₂ : E.n⁻¹ * g.θ x * E.n = y := by rw [hx]; group
    unfold U V
    rw [h₁, ← g.parabolic, conjugate_iff E f g L, h₂]
  have eq : U = V := by
    apply h.eq_of_conjugate_of_le (base _) (base _) a
    ext y
    simpa using (key y).symm
  refine ⟨inj eq, ?_⟩
  change a ∈ V
  rw [← eq]
  exact h.mem_of_conjugate_le (base _) a (fun y hy => (key y).mpr (base _ hy))

omit [LinearOrder ι] in
private theorem roots_of_faces (e : ι ↪ κ) (a : Equiv.Perm ι) (b : Equiv.Perm κ)
    (he : ∀ s, (face e s).map b.toEmbedding = face e (s.map a.toEmbedding)) (i : ι) :
    b (e i) = e (a i) := by
  have h₀ : b (e i) ∉ face e ∅ := by
    have h := he ∅
    rw [map_empty] at h
    rw [← h]
    exact fun h' => notMem_empty _ ((mem_face e i ∅).mp ((mem_map' b.toEmbedding).mp h'))
  have h₁ : b (e i) ∈ face e {a i} := by
    have h := he {i}
    rw [map_singleton, Equiv.toEmbedding_apply] at h
    rw [← h]
    exact (mem_map' b.toEmbedding).mpr ((mem_face e i {i}).mpr (mem_singleton_self i))
  rw [face, map_singleton, mem_union, mem_singleton] at h₁
  exact h₁.resolve_left (fun hx => h₀ (mem_union_left _ hx))

/-- Two twists compatible with the coarse parabolic preserve the face and
its translating element modulo the required parabolics, provided the ambient
parabolics are distinctly indexed overgroups of the Borel of a Tits system. -/
def ofTits (L : LeviCompatibility E.Q E.N E.b g.θ f.θ)
    (h : Group.IsTitsSystem P N q S) (base : ∀ s, P ≤ D.P s) (inj : Function.Injective D.P) :
    FaceAction E where
  inner := f
  outer := g
  levi := L
  roots := roots_of_faces E.e f.a g.a (fun s => (conjugate_face E f g L h base inj s).1)
  translate t := by
    obtain ⟨s,hs⟩ := (Equiv.finsetCongr f.a).surjective t
    rw [← hs]
    exact (conjugate_face E f g L h base inj s).2

end FaceAction
end Langlands.Aubert.Twisted
