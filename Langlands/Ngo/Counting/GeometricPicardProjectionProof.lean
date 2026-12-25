import Langlands.Ngo.Counting.GeometricPicardProjection
import Langlands.Ngo.Local.PicardPointsTwistsProof

/-! # Realizing projection and coefficient automorphisms on framed twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.Ngo.Local

universe u

private theorem actionOnClasses {X G H : Type*} [Group G] [Group H]
    (q : X → G) (hq : Function.Surjective q) (f : X → H) (e : G ≃* H)
    (he : ∀ x, e (q x) = f x) (τ : X → X) (a : G ≃* G)
    (ha : ∀ x, a (q x) = q (τ x)) :
    ∃ s : H ≃* H, (∀ x, s (f x) = f (τ x)) ∧
      (∀ s' : H ≃* H, (∀ x, s' (f x) = f (τ x)) → s' = s) ∧
      ∀ y, e (a y) = s (e y) := by
  let s := (e.symm.trans a).trans e
  have hs (y) : e (a y) = s (e y) := by simp [s]
  have hf (x) : s (f x) = f (τ x) := by rw [← he, ← hs, ha, he]
  refine ⟨s, hf, ?_, hs⟩
  intro s' hs'
  apply MulEquiv.ext
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := hq y
  rw [he, hs', hf]

set_option maxHeartbeats 1700000 in
/-- The comparison on geometric twists realizes the coefficient action
uniquely and carries the neutral projection to extension of torsors. -/
theorem geometricPicardProjection : GeometricPicardProjectionStatement.{u} := by
  intro K F _ _ _ _ _ _ _ _ _ J b _ hb M hM E
  let := geometricModel_comm b hb M
  let := geometricModel_smooth b hb M hM
  obtain ⟨e, he, _, hproj⟩ := picardPointsTwists b hb M
  have he' (x) : e (picardClass M E x) = geometricTwistClass b hb M hM x := he x
  refine ⟨e, he', ?_, ?_⟩
  · intro τ hτ
    exact actionOnClasses (picardClass M E) (picardClass_surjective M E)
      (geometricTwistClass b hb M hM) e he' (rationalConjugate F E J.toGrp τ)
      (picardAut M E τ hτ) (picardAut_class M E τ hτ)
  intro D _
  let := geometricModel_comm b hb D.neutral
  let := geometricModel_smooth b hb D.neutral D.neutral_smooth
  obtain ⟨r, hr, _, _⟩ := picardPointsTwists b hb D.neutral
  obtain ⟨p, ⟨hp, _, hpr⟩, _⟩ := hproj D.neutral (toNeutralModel M D hM)
  have hs (y) : r (neutralProjection M D hM E y) =
      geometricNeutralProjection b hb M hM D (e y) := by
    have hy : neutralProjection M D hM E y = p y := by
      obtain ⟨x, rfl⟩ := picardClass_surjective M E y
      exact (neutralProjection_class M D hM E x).trans (hp x).symm
    exact (congrArg r hy).trans (hpr r hr y)
  refine ⟨r, fun x => hr x, ?_, hs⟩
  intro z
  obtain ⟨w, rfl⟩ := r.surjective z
  obtain ⟨y, rfl⟩ := neutralProjection_surjective M D hM E w
  exact ⟨e y, (hs y).symm⟩

end Langlands.Ngo.Counting
