import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Comparing modules by the identity coset of a finite quotient -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped Classical
namespace Langlands.RealReductive.GKModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i j
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {I : Type i} [Group I] [Fintype I]
  {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,j} R}

/-- Sum the translates of a linear map by the chosen compact representatives. -/
def cosetSum (X : GKModule.{u,v,w} R) (Y : GKModule.{u,v,j} R) (s : I → R.maximalCompact)
    (f : X.Space →ₗ[ℂ] Y.Space) : X.Space →ₗ[ℂ] Y.Space :=
  ∑ a, (Y.compactAction (s a)).comp (f.comp (X.compactAction (s a)⁻¹))

omit [Group I] in
theorem cosetSum_apply (s : I → R.maximalCompact) (f : X.Space →ₗ[ℂ] Y.Space) (x : X.Space) :
    X.cosetSum Y s f x = ∑ a, Y.compactAction (s a) (f (X.compactAction (s a)⁻¹ x)) := by
  simp only [cosetSum, LinearMap.sum_apply, LinearMap.comp_apply]

/-- The identity coset projection commutes with the Lie algebra and the
kernel of the quotient. Distinct translates have disjoint support, and all
translates together resolve the identity. -/
def IsCosetProjection (X : GKModule.{u,v,w} R) (p : R.maximalCompact →* I)
    (s : I → R.maximalCompact) (P : Module.End ℂ X.Space) : Prop :=
  Function.RightInverse s p ∧
  (∀ x, P (P x) = P x) ∧
  (∀ k, p k = 1 → ∀ x, P (X.compactAction k x) = X.compactAction k (P x)) ∧
  (∀ Z x, P (X.lieAction Z x) = X.lieAction Z (P x)) ∧
  (∀ k, p k ≠ 1 → ∀ x, P (X.compactAction k (P x)) = 0) ∧
  ∀ x, X.cosetSum X s P x = x

variable {p : R.maximalCompact →* I} {s : I → R.maximalCompact}
  {P : Module.End ℂ X.Space} {Q : Module.End ℂ Y.Space}

/-- Transporting a kernel intertwiner over the quotient gives a full
intertwiner if the original map respects the Lie action. -/
theorem isIntertwiner_cosetSum (hs : Function.RightInverse s p)
    (f : X.Space →ₗ[ℂ] Y.Space)
    (hk : ∀ k, p k = 1 → ∀ x, f (X.compactAction k x) = Y.compactAction k (f x))
    (hl : ∀ Z x, f (X.lieAction Z x) = Y.lieAction Z (f x)) :
    X.IsIntertwiner Y (X.cosetSum Y s f) := by
  constructor
  · intro k x
    rw [cosetSum_apply, cosetSum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (p k)⁻¹) _ _ fun a => ?_
    let b := (p k)⁻¹ * a
    let h := (s a)⁻¹ * k * s b
    have hh : p h = 1 := by
      simp only [h, map_mul, map_inv, hs _, b]
      group
    have he : (s a)⁻¹ * k = h * (s b)⁻¹ := (mul_inv_cancel_right _ _).symm
    change _ = Y.compactAction k (Y.compactAction (s b) (f (X.compactAction (s b)⁻¹ x)))
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hk h hh,
      ← Module.End.mul_apply, ← map_mul, show s a * h = k * s b by dsimp [h]; group,
      map_mul, Module.End.mul_apply]
  · intro Z x
    rw [cosetSum_apply, cosetSum_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have had : R.harishChandraPair.ad (s a) (R.harishChandraPair.ad (s a)⁻¹ Z) = Z := by
      change (R.harishChandraPair.ad (s a) * R.harishChandraPair.ad (s a)⁻¹) Z = Z
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [X.compatible.2.2.2, hl, Y.compatible.2.2.2, had]

private theorem cosetSum_leftInverse (hP : X.IsCosetProjection p s P)
    (hQ : Y.IsCosetProjection p s Q) (f : X.Space →ₗ[ℂ] Y.Space) (g : Y.Space →ₗ[ℂ] X.Space)
    (hgf : ∀ x, g (f x) = P x) (hf : ∀ x, Q (f x) = f x) (hg : ∀ y, g (Q y) = g y) :
    Function.LeftInverse (Y.cosetSum X s g) (X.cosetSum Y s f) := by
  intro x
  have hs := hP.1
  rw [cosetSum_apply, cosetSum_apply]
  refine Eq.trans ?_ ((X.cosetSum_apply (Y := X) s P x).symm.trans (hP.2.2.2.2.2 x))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, map_sum, Finset.sum_eq_single a]
  · rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hgf]
  · intro b _ hba
    have hne : p ((s a)⁻¹ * s b) ≠ 1 := by
      rw [map_mul, map_inv, hs _, hs _, ne_eq, inv_mul_eq_one]
      exact Ne.symm hba
    rw [← Module.End.mul_apply, ← map_mul, ← hg, ← hf, hQ.2.2.2.2.1 _ hne, map_zero]
  · simp

/-- Inverse comparisons on the identity coset extend to an equivalence of
the full modules. Only the forward map needs intertwining hypotheses. -/
theorem IsCosetProjection.isEquivalent (hP : X.IsCosetProjection p s P)
    (hQ : Y.IsCosetProjection p s Q) (f : X.Space →ₗ[ℂ] Y.Space) (g : Y.Space →ₗ[ℂ] X.Space)
    (hgf : ∀ x, g (f x) = P x) (hfg : ∀ y, f (g y) = Q y)
    (hf : ∀ x, Q (f x) = f x) (hg : ∀ y, P (g y) = g y)
    (hk : ∀ k, p k = 1 → ∀ x, f (X.compactAction k x) = Y.compactAction k (f x))
    (hl : ∀ Z x, f (X.lieAction Z x) = Y.lieAction Z (f x)) : X.IsEquivalent Y := by
  have h₁ := cosetSum_leftInverse hP hQ f g hgf hf (fun y => by rw [← hfg, hgf, hg])
  have h₂ := cosetSum_leftInverse hQ hP g f hfg hg (fun x => by rw [← hgf, hfg, hf])
  exact ⟨LinearEquiv.ofBijective _ ⟨h₁.injective,h₂.surjective⟩,
    isIntertwiner_cosetSum hP.1 f hk hl⟩

end Langlands.RealReductive.GKModule
