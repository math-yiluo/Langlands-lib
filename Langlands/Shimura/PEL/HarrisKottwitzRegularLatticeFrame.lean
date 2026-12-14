import Langlands.Shimura.PEL.RegularSelfDualLattice

/-! # Equivariant coordinates from generators of two lattices -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module

variable {O k A M : Type} [CommRing O] [Field k] [Ring A] [Algebra k A] [Algebra O A]
    [AddCommGroup M] [Module k M] [Module O M]
    (ρ : A →ₐ[k] Module.End k M) (Λ : Submodule O A) (N : Submodule O M)

/-- An equivariant identification of two lattices inside their ambient vector spaces. -/
structure RegularLatticeFrame where
  frame : A ≃ₗ[k] M
  left (a x : A) : frame (a * x) = ρ a (frame x)
  mem (x : A) : frame x ∈ N ↔ x ∈ Λ

namespace RegularLatticeFrame

omit [Algebra O A] in
private theorem orbit_bijective [FiniteDimensional k A] [FiniteDimensional k M]
    (hd : finrank k A = finrank k M) (hN : Submodule.span k (N : Set M) = ⊤)
    (u : A →ₗ[k] M) (hu : ∀ y ∈ N, ∃ a : A, u a = y) : Function.Bijective u := by
  have surj : Function.Surjective u := by
    apply LinearMap.range_eq_top.mp
    rw [eq_top_iff, ← hN, Submodule.span_le]
    exact fun y hy => hu y hy
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr surj, surj⟩

/-- The two orbit maps identify the ambient spaces and the integral orbits. -/
def ofGenerators [FiniteDimensional k A] [FiniteDimensional k M]
    (hd : finrank k A = finrank k M) (hΛ : Submodule.span k (Λ : Set A) = ⊤)
    (hN : Submodule.span k (N : Set M) = ⊤) (T : Set A) (b : A) (w : M)
    (hb : ∀ x, x ∈ Λ ↔ ∃ a ∈ T, a * b = x)
    (hw : ∀ y, y ∈ N ↔ ∃ a ∈ T, ρ a w = y) : RegularLatticeFrame ρ Λ N := by
  let u := LinearMap.mulRight k b
  let v : A →ₗ[k] M := (LinearMap.applyₗ w).comp ρ.toLinearMap
  let e := LinearEquiv.ofBijective u (orbit_bijective Λ rfl hΛ u (by
    intro x hx
    obtain ⟨a,_,ha⟩ := (hb _).mp hx
    exact ⟨a,ha⟩))
  let f := LinearEquiv.ofBijective v (orbit_bijective N hd hN v (by
    intro y hy
    obtain ⟨a,_,ha⟩ := (hw _).mp hy
    exact ⟨a,ha⟩))
  let g := e.symm.trans f
  have hg (a : A) : g (a * b) = ρ a w := show f (e.symm (e a)) = f a by rw [e.symm_apply_apply]
  refine ⟨g, ?_, ?_⟩
  · intro a x
    obtain ⟨z,rfl⟩ := e.surjective x
    change g (a * (z * b)) = ρ a (g (z * b))
    rw [← mul_assoc, hg, hg, map_mul]
    rfl
  · intro x
    rw [hw, hb]
    exact exists_congr fun a => and_congr_right fun _ => by rw [← hg, g.injective.eq_iff]

variable {ρ Λ N} (e : RegularLatticeFrame ρ Λ N)

/-- Pairing in the chosen coordinates. -/
def pull (φ : LinearMap.BilinForm k M) : LinearMap.BilinForm k A :=
  φ.comp e.frame.toLinearMap e.frame.toLinearMap

theorem pull_nondegenerate (φ : LinearMap.BilinForm k M) (hφ : φ.Nondegenerate) :
    (e.pull φ).Nondegenerate := by
  constructor
  · intro x hx
    apply e.frame.map_eq_zero_iff.mp
    exact hφ.1 _ (fun y => by obtain ⟨z,rfl⟩ := e.frame.surjective y; exact hx z)
  · intro x hx
    apply e.frame.map_eq_zero_iff.mp
    exact hφ.2 _ (fun y => by obtain ⟨z,rfl⟩ := e.frame.surjective y; exact hx z)

theorem pull_left (φ : LinearMap.BilinForm k M) (σ : AlgebraInvolution k A)
    (h : ∀ a x y, φ (ρ a x) y = φ x (ρ (σ a) y)) : FormRespectsInvolution σ (e.pull φ) := by
  intro a x y
  change φ (e.frame (a * x)) (e.frame y) = φ (e.frame x) (e.frame (σ a * y))
  rw [e.left, e.left, h]

theorem pull_selfDual [Algebra O k] (φ : LinearMap.BilinForm k M)
    (h : ∀ x, x ∈ N ↔ ∀ y ∈ N, φ x y ∈ (algebraMap O k).range) (x : A) :
    x ∈ Λ ↔ ∀ y ∈ Λ, e.pull φ x y ∈ (algebraMap O k).range := by
  rw [← e.mem, h]
  refine ⟨fun hx y hy => hx _ ((e.mem _).mpr hy), fun hx y hy => ?_⟩
  obtain ⟨z,rfl⟩ := e.frame.surjective y
  exact hx z ((e.mem z).mp hy)

/-- Correct an equivariant frame by a right multiplication isometry of its lattice. -/
def correct (ψ : LinearMap.BilinForm k A) (φ : LinearMap.BilinForm k M)
    (u : RightLatticeIsometry Λ Λ ψ (e.pull φ)) :
    {f : RegularLatticeFrame ρ Λ N // ∀ x y, φ (f.frame x) (f.frame y) = ψ x y} := by
  refine ⟨⟨(u.unit.mulRightLinearEquiv k).trans e.frame, ?_, ?_⟩, u.isometry⟩
  · intro a x
    change e.frame (a * x * (u.unit : A)) = ρ a (e.frame (x * (u.unit : A)))
    rw [mul_assoc, e.left]
  · exact fun x => (e.mem _).trans (u.mem_iff x)

end RegularLatticeFrame
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
