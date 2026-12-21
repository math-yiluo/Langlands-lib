import Langlands.Endoscopy.GenericIntertwining.RootEntries
import Langlands.GroupScheme.IntegralModel.DynamicUnipotentCoordinates
import Langlands.GroupScheme.Dynamic.UnipotentTriangularCoordinates

/-! # Integral polynomial coordinates for entry measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable GaloisPointComparison
open GroupScheme.Corepresented.UnipotentPrimitive GroupScheme.IntegralModel.DynamicUnipotent

universe u v w

/-- Coordinates with triangular left translations and the standard integral box. -/
structure IntegralChart (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    (A : Type v) [Group A] [TopologicalSpace A] (H : Set A) where
  n : ℕ
  param : (Fin n → k) ≃ₜ A
  rank : Fin n → ℕ
  lower : ∀ a : A, ∀ i : Fin n, ∀ x y : Fin n → k,
    (∀ j, rank j < rank i → x j = y j) →
      param.symm (a * param x) i - x i = param.symm (a * param y) i - y i
  level : ∀ x, param x ∈ H ↔ ∀ j, x j ∈ Set.range (algebraMap ↥𝒪[k] k)

namespace IntegralChart

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For an integral cocharacter of a smooth affine model, the level cut out by
ambient integral points is the standard box in homogeneous coordinates. -/
theorem nonempty_of_model {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (M : IntegralModel ↥𝒪[F] F G) [Smooth M.group.X.hom]
    (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group) :
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    Nonempty (IntegralChart F (IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (M.genericCocharacter χ)))
      {t | (t : rationalPoints G) ∈ M.integralPoints}) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  obtain ⟨n, d, y, hd, hhom, hy⟩ := exists_coordinates M χ
  let E := subgroupCoordinates M χ hy
  refine ⟨⟨n, E, d, ?_, ?_⟩⟩
  · intro g i v v' he
    let w := v' - v
    have hw : ∀ j, d j ≤ d i - 1 → w j = 0 := by
      intro j hj
      exact sub_eq_zero.mpr (he j (by have := hd i; omega)).symm
    have hh := symm_mul_apply_add_of_mulEquiv hy d hhom hd (subgroupMulEquiv M χ)
      E.toEquiv (fun h j => subgroupCoordinates_symm_apply M χ hy h j) g v w (d i - 1) hw i (by omega)
    change E.symm (g * E (v+w)) i = E.symm (g * E v) i + w i at hh
    rw [show v + w = v' by dsimp [w]; abel] at hh
    rw [hh]
    simp only [w, Pi.sub_apply]
    abel
  · intro x
    exact Set.ext_iff.mp (subgroupCoordinates_preimage_integralPoints M χ hy) x

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    {A : Type v} [Group A] [TopologicalSpace A] {H : Set A}

/-- Transfer the chart to a continuously isomorphic group with the same level. -/
def transport (q : IntegralChart k A H) {B : Type w} [Group B] [TopologicalSpace B] {H' : Set B}
    (e : A ≃ₜ* B) (he : ∀ x, e x ∈ H' ↔ x ∈ H) : IntegralChart k B H' where
  n := q.n
  param := q.param.trans e.toHomeomorph
  rank := q.rank
  lower a i x y h := by
    change q.param.symm (e.symm (a * e (q.param x))) i - x i =
      q.param.symm (e.symm (a * e (q.param y))) i - y i
    rw [map_mul e.symm, map_mul e.symm, e.symm_apply_apply, e.symm_apply_apply]
    exact q.lower (e.symm a) i x y h
  level x := (he (q.param x)).trans (q.level x)

variable [MeasurableSpace k] {m : ℕ}

/-- Index homogeneous coordinates by the scalar positions in the root factors. -/
def triangular (q : IntegralChart k A H) (C : RootEntries m k) (I : Finset (Root m))
    (σ : C.Slot I ≃ Fin q.n) : C.Triangular I A where
  param := {
    toFun x := q.param (x ∘ σ.symm)
    invFun a := q.param.symm a ∘ σ
    left_inv x := by ext i; simp
    right_inv a := by simp [Function.comp_def]
    continuous_toFun := q.param.continuous.comp (continuous_pi fun i => continuous_apply _)
    continuous_invFun := continuous_pi fun i => (continuous_apply _).comp q.param.symm.continuous }
  rank i := q.rank (σ i)
  lower a i x y h := by
    have hh := q.lower a (σ i) (x ∘ σ.symm) (y ∘ σ.symm) (by
      intro j hj
      exact h (σ.symm j) (by simpa using hj))
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hh
    exact hh

/-- With the integral test in each position, the entry test is precisely level membership. -/
theorem triangular_level (q : IntegralChart k A H) (C : RootEntries m k) (I : Finset (Root m))
    (σ : C.Slot I ≃ Fin q.n) (ht : ∀ i : C.Slot I,
    C.test i.1 i.2 = Set.range (algebraMap ↥𝒪[k] k)) (x : C.Slot I → k) :
    (q.triangular C I σ).param x ∈ H ↔ ∀ i, x i ∈ C.test i.1 i.2 := by
  change q.param (x ∘ σ.symm) ∈ H ↔ _
  rw [q.level]
  simp only [ht, Function.comp_apply]
  exact ⟨fun h i => by simpa using h (σ i), fun h i => h (σ.symm i)⟩

end IntegralChart
end Langlands.Endoscopy.GenericIntertwining
