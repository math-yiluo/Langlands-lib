import Langlands.Ngo.Nonstandard.CapContraction
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Projection

/-! # Specialization of equivariant cap endomorphisms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped TensorProduct
open Representation

namespace Langlands.Ngo.Nonstandard

variable {F V W M N Γ : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup M] [Module F M]
    [Module (ExteriorAlgebra F W) M] [IsScalarTower F (ExteriorAlgebra F W) M]
    [AddCommGroup N] [Module F N] [Module (ExteriorAlgebra F V) N]
    [IsScalarTower F (ExteriorAlgebra F V) N] [Group Γ]

/-- Transport equivariant endomorphisms of the generic row to one ordinary
row at the specialization. The map must preserve the specified caps. -/
def HasCapTransport (ρ : Representation F Γ M) (i : V →ₗ[F] W)
    (N : Type*) [AddCommGroup N] [Module F N] [Module (ExteriorAlgebra F V) N] : Prop :=
  ∃ T : IntertwiningMap ρ ρ →+* Module.End F N, ∀ v : V, ∃ L : IntertwiningMap ρ ρ,
    (∀ x, L x = ExteriorAlgebra.ι F (i v) • x) ∧
    ∀ y, T L y = ExteriorAlgebra.ι F v • y

/-- A pointwise fixed image with stable complement admits an invariant retraction. -/
theorem invariant_retraction (τ : Representation F Γ W) (i : V →ₗ[F] W)
    (hi : Function.Injective i) (fixed : ∀ g v, τ g (i v) = i v)
    (U : Submodule F W) (compl : IsCompl (LinearMap.range i) U)
    (stable : ∀ g w, w ∈ U → τ g w ∈ U) :
    ∃ p : W →ₗ[F] V, (∀ v, p (i v) = v) ∧ ∀ g w, p (τ g w) = p w := by
  let e := LinearEquiv.ofInjective i hi
  let P := (LinearMap.range i).projectionOnto U compl
  refine ⟨e.symm.toLinearMap.comp P, ?_, ?_⟩
  · intro v
    change e.symm (P (e v)) = v
    rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]
  · intro g w
    obtain ⟨_, ⟨v, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.mp
      (show w ∈ LinearMap.range i ⊔ U by rw [compl.sup_eq_top]; trivial)
    have h : ∀ x ∈ U, P x = 0 := fun _ hx =>
      (Submodule.projectionOnto_apply_eq_zero_iff compl).mpr hx
    simp only [LinearMap.comp_apply, map_add, fixed, h u hu, h _ (stable g u hu)]

/-- A free equivariant presentation and a split constant subspace on the
strict local base yield contractions after specialization. -/
theorem HasCapTransport.free_of_presentation [Module.Finite F V] [Module.Finite F N]
    {ρ : Representation F Γ M} {i : V →ₗ[F] W} (h : HasCapTransport ρ i N)
    {E : Type*} [AddCommGroup E] [Module F E]
    (μ : (ExteriorAlgebra F W ⊗[F] E) ≃ₗ[ExteriorAlgebra F W] M)
    (τ : Representation F Γ W) (ε : Representation F Γ E)
    (equiv : ∀ g t, μ (TensorProduct.map (ExteriorAlgebra.map (τ g)).toLinearMap (ε g) t) =
      ρ g (μ t)) (p : W →ₗ[F] V) (left : ∀ v, p (i v) = v)
    (inv : ∀ g w, p (τ g w) = p w) : Module.Free (ExteriorAlgebra F V) N := by
  classical
  obtain ⟨T, hT⟩ := h
  let b := Module.finBasis F V
  let d := fun j => (b.coord j).comp p
  let D : Fin (Module.finrank F V) → IntertwiningMap ρ ρ := fun j =>
    (capContraction μ (d j)).intertwiningMap_of_isIntertwiningMap ρ ρ fun g =>
      capContraction_commutes μ (d j) (τ g) (ε g) (ρ g)
        (fun w => by simp only [d, LinearMap.comp_apply, inv]) (equiv g)
  refine (Langlands.Algebra.exteriorContraction F V _ b).1 N (fun j => T (D j)) ?_
  intro j k y
  obtain ⟨L, hl, ht⟩ := hT (b k)
  have rel : D j * L + L * D j = if j = k then 1 else 0 := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change D j (L x) + L (D j x) = _
    rw [hl, hl]
    change capContraction μ (d j) _ + _ • capContraction μ (d j) x = _
    rw [capContraction_generator]
    by_cases hj : j = k
    · subst k
      simp [d, left]
    · simp [d, left, hj]
  have rel' := congrArg T rel
  rw [map_add, map_mul, map_mul, apply_ite T, map_one, map_zero] at rel'
  rw [← ht, ← ht, ← Module.End.mul_apply, ← Module.End.mul_apply, ← LinearMap.add_apply, rel']
  split <;> rfl

/-- Obtain the free presentation using semisimplicity on the larger open,
then restrict to the local group. Only this latter group is required to
fix the image of the smaller Tate space and preserve a complement. -/
theorem HasCapTransport.free_of_monodromy [Module.Finite F V] [Module.Finite F W]
    [Module.Finite F N] [Module.Free (ExteriorAlgebra F W) M]
    {G : Type*} [Group G] (φ : Γ →* G) (τ : Representation F G W)
    (ρ : Representation F G M) (ℳ : ℤ → Subrepresentation ρ)
    [DirectSum.Decomposition (fun k => (ℳ k).toSubmodule)]
    (ss : ∀ k, Representation.IsSemisimpleRepresentation (ℳ k).toRepresentation)
    (low : ∀ (w : W) (k : ℤ) (x : M), x ∈ (ℳ k).toSubmodule →
      ExteriorAlgebra.ι F w • x ∈ (ℳ (k - 1)).toSubmodule)
    (eqv : ∀ (g : G) (w : W) (x : M),
      ρ g (ExteriorAlgebra.ι F w • x) = ExteriorAlgebra.ι F (τ g w) • ρ g x)
    {i : V →ₗ[F] W} (h : HasCapTransport (ρ.comp φ) i N)
    (hi : Function.Injective i) (fixed : ∀ g v, τ (φ g) (i v) = i v)
    (split : ∃ U : Submodule F W, IsCompl (LinearMap.range i) U ∧
      ∀ g w, w ∈ U → τ (φ g) w ∈ U) : Module.Free (ExteriorAlgebra F V) N := by
  obtain ⟨U, compl, stable⟩ := split
  obtain ⟨p, left, inv⟩ := invariant_retraction (τ.comp φ) i hi fixed U compl stable
  obtain ⟨E, μ, _, _, equiv, _⟩ :=
    Langlands.Algebra.exteriorMonodromy F W M G τ ρ ℳ ss low eqv
  exact h.free_of_presentation μ (τ.comp φ) (E.toRepresentation.comp φ)
    (fun g => equiv (φ g)) p left inv

end Langlands.Ngo.Nonstandard
