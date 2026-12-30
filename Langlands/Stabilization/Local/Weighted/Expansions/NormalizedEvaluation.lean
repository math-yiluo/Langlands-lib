import Langlands.Stabilization.Local.Weighted.Expansions.RankOneOrders

/-! # Evaluation of normalized products after projection -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Filter
open scoped Topology

universe u v

namespace RankOne

/-- The value at zero of a normalized family on fixed models, tested
weakly. The raw family and the scalar need not be defined by their
limits at zero. -/
def NormalizedValue {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (r : ℂ → ℂ) (A : ℂ → V →ₗ[ℂ] W) (a : V →ₗ[ℂ] W) : Prop :=
  ∀ (x : V) (l : Module.Dual ℂ W),
    Tendsto (fun z => r z * l (A z x)) (𝓝[≠] (0 : ℂ)) (𝓝 (l (a x)))

/-- Two products of normalized factors along a path of parabolics.
For each pair of adjacent factors the projections intertwine the
unnormalized integrals on a region of convergence. -/
inductive NormalizedPath {V : Type u} [AddCommGroup V] [Module ℂ V]
    {X : Type v} [AddCommGroup X] [Module ℂ X] (p : V →ₗ[ℂ] X) :
    {W : Type u} → [AddCommGroup W] → [Module ℂ W] →
    {Y : Type v} → [AddCommGroup Y] → [Module ℂ Y] →
    (W →ₗ[ℂ] Y) → (V →ₗ[ℂ] W) → (X →ₗ[ℂ] Y) → Prop where
  | refl : NormalizedPath p p LinearMap.id LinearMap.id
  | step {W Z : Type u} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
      {Y T : Type v} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
      {q : W →ₗ[ℂ] Y} {s : Z →ₗ[ℂ] T} {a : V →ₗ[ℂ] W} {b : X →ₗ[ℂ] Y}
      {c : W →ₗ[ℂ] Z} {d : Y →ₗ[ℂ] T}
      (prev : NormalizedPath p q a b)
      (A : ℂ → W →ₗ[ℂ] Z) (B : ℂ → Y →ₗ[ℂ] T) (r : ℂ → ℂ)
      (hA : WeakMeromorphic A) (hB : WeakMeromorphic B)
      (compare : ∀ x, ∃ t : ℂ, ∀ᶠ z in 𝓝 t, s (A z x) = B z (q x))
      (hc : NormalizedValue r A c) (hd : NormalizedValue r B d) :
      NormalizedPath p s (c.comp a) (d.comp b)

end RankOne

/-- Passing the projection through the normalized intertwining operator. -/
def NormalizedEvaluationStatement : Prop :=
  ∀ {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {X Y : Type v} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {p : V →ₗ[ℂ] X} {q : W →ₗ[ℂ] Y} {a : V →ₗ[ℂ] W} {b : X →ₗ[ℂ] Y},
    RankOne.NormalizedPath p q a b → ∀ x, q (a x) = b (p x)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormalizedEvaluationStatement
