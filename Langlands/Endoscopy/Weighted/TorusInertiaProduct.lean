import Langlands.Endoscopy.Weighted.TorusInertiaIndex
import Langlands.Endoscopy.Weighted.CoverRatioComposition

/-! # Isogenies and the arithmetic endomorphism of inertia coinvariants -/

noncomputable section
open Representation
open scoped nonZeroDivisors

namespace Langlands.Endoscopy.Weighted.TorusIndex
open CentralProjection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private theorem finite_of_killed {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    {n : ℕ} (hn : 0 < n) (h : ∀ z : M, n • z = 0) : Finite M := by
  apply Module.finite_of_fg_torsion
  intro z
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
  change (n : ℤ) • z = 0
  rw [natCast_zsmul, h]

private theorem ratio_under_maps {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N]
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] M) {n : ℕ} (hn : 0 < n)
    (hf : ∀ x, g (f x) = n • x) (hg : ∀ y, f (g y) = n • y)
    (s : Module.End ℤ M) (t : Module.End ℤ N) (he : ∀ x, f (s x) = t (f x)) :
    linearRatio s = linearRatio t := by
  apply linearRatio_square f s t _ _ he
  · apply finite_of_killed hn
    intro z
    apply Subtype.ext
    change n • z.val = 0
    rw [← hf, LinearMap.mem_ker.mp z.property, map_zero]
  · apply finite_of_killed hn
    intro z
    obtain ⟨y,rfl⟩ := (LinearMap.range f).mkQ_surjective z
    rw [← map_nsmul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨g y,hg y⟩

variable {Γ X Y Z : Type*} [Group Γ] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  (ρ : Representation ℤ Γ X) (σ : Representation ℤ Γ Y) (τ : Representation ℤ Γ Z)

/-- A product decomposition up to isogeny, given by the two integral maps. -/
structure ProductIsogeny where
  n : ℕ
  pos : 0 < n
  f : X →ₗ[ℤ] Y × Z
  g : Y × Z →ₗ[ℤ] X
  forward : ∀ a x, f (ρ a x) = (σ a (f x).1, τ a (f x).2)
  backward : ∀ a y z, g (σ a y, τ a z) = ρ a (g (y,z))
  gf : ∀ x, g (f x) = n • x
  fg : ∀ w, f (g w) = n • w

namespace ProductIsogeny
variable {ρ σ τ} (e : ProductIsogeny ρ σ τ) (I : Subgroup Γ)
local notation "PX" => Coinvariants.mk (restriction ρ I)
local notation "PY" => Coinvariants.mk (restriction σ I)
local notation "PZ" => Coinvariants.mk (restriction τ I)
local notation "M" => Coinvariants (restriction ρ I)
local notation "N" => Coinvariants (restriction σ I) × Coinvariants (restriction τ I)

def push : M →ₗ[ℤ] N :=
  Coinvariants.lift _ (((PY).prodMap PZ).comp e.f) fun i => by
    apply LinearMap.ext
    intro x
    change (PY).prodMap PZ (e.f (ρ i.val x)) = (PY).prodMap PZ (e.f x)
    rw [e.forward, LinearMap.prodMap_apply, LinearMap.prodMap_apply]
    exact Prod.ext (Coinvariants.mk_self_apply (restriction σ I) i _)
      (Coinvariants.mk_self_apply (restriction τ I) i _)

def pullback : N →ₗ[ℤ] M :=
  (Coinvariants.lift (restriction σ I)
    ((PX).comp (e.g.comp (LinearMap.inl ℤ Y Z))) (fun i => by
      apply LinearMap.ext
      intro y
      change PX (e.g (σ i.val y,0)) = PX (e.g (y,0))
      rw [← map_zero (τ i.val), e.backward, map_zero]
      exact Coinvariants.mk_self_apply (restriction ρ I) i _)).coprod
  (Coinvariants.lift (restriction τ I)
    ((PX).comp (e.g.comp (LinearMap.inr ℤ Y Z))) (fun i => by
      apply LinearMap.ext
      intro z
      change PX (e.g (0,τ i.val z)) = PX (e.g (0,z))
      rw [← map_zero (σ i.val), e.backward, map_zero]
      exact Coinvariants.mk_self_apply (restriction ρ I) i _))

theorem push_mk (x : X) :
    e.push I (PX x) = (PY (e.f x).1,PZ (e.f x).2) := rfl

theorem pullback_mk (y : Y) (z : Z) : e.pullback I (PY y,PZ z) = PX (e.g (y,z)) := by
  change PX (e.g (y,0)) + PX (e.g (0,z)) = _
  rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem pullback_push (x : M) : e.pullback I (e.push I x) = e.n • x := by
  obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective _ x
  rw [push_mk, pullback_mk, e.gf, map_nsmul]

theorem push_pullback (w : N) : e.push I (e.pullback I w) = e.n • w := by
  obtain ⟨y,z⟩ := w
  obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective _ y
  obtain ⟨z,rfl⟩ := Coinvariants.mk_surjective _ z
  rw [pullback_mk, push_mk, e.fg]
  exact Prod.ext (map_nsmul (PY) _ _) (map_nsmul (PZ) _ _)

variable [I.Normal] (φ : Γ) (q : ℕ)

theorem square (x : M) :
    e.push I (difference ρ I φ q x) =
      (difference σ I φ q).prodMap (difference τ I φ q) (e.push I x) := by
  obtain ⟨x,rfl⟩ := Coinvariants.mk_surjective _ x
  rw [difference_mk, push_mk, push_mk, LinearMap.prodMap_apply, difference_mk, difference_mk,
    map_sub, map_nsmul, e.forward]
  rfl

include e in
theorem ratio [Module.Finite ℤ X] [Module.Finite ℤ Y] [Module.Finite ℤ Z] :
    linearRatio (difference ρ I φ q) =
      linearRatio (difference σ I φ q) * linearRatio (difference τ I φ q) := by
  have : Module.Finite ℤ M :=
    Module.Finite.of_surjective (PX) (Coinvariants.mk_surjective _)
  have : Module.Finite ℤ (Coinvariants (restriction σ I)) :=
    Module.Finite.of_surjective (PY) (Coinvariants.mk_surjective _)
  have : Module.Finite ℤ (Coinvariants (restriction τ I)) :=
    Module.Finite.of_surjective (PZ) (Coinvariants.mk_surjective _)
  rw [← linearRatio_prod]
  exact ratio_under_maps (e.push I) (e.pullback I) e.pos (e.pullback_push I)
    (e.push_pullback I) _ _ (e.square I φ q)

end ProductIsogeny
end Langlands.Endoscopy.Weighted.TorusIndex
