import Langlands.Algebra.PBWCoinductionIntersection
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Coinduction on a complementary Lie subalgebra -/

noncomputable section

namespace Langlands.Algebra.UniversalEnveloping

open Langlands.Archimedean.InfinitesimalCharacter (envInduction)
open UniversalEnvelopingAlgebra

variable {𝔤 E F : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {Q N : LieSubalgebra ℂ 𝔤}

local notation "U" => UniversalEnvelopingAlgebra ℂ

private theorem scalar_of_disjoint (h : Disjoint Q.toSubmodule N.toSubmodule)
    (x : U ↥(Q ⊓ N)) : ∃ c : ℂ, x = algebraMap ℂ _ c := by
  induction x using envInduction with
  | algebraMap c => exact ⟨c, rfl⟩
  | ι x =>
    have hx : x = 0 := Subtype.ext (Submodule.disjoint_def.mp h _ x.2.1 x.2.2)
    exact ⟨0, by rw [hx, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (map_add _ _ _).symm⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, (map_mul _ _ _).symm⟩

variable [FiniteDimensional ℂ 𝔤] (h : IsCompl Q.toSubmodule N.toSubmodule)
  (ρ : U Q →ₐ[ℂ] Module.End ℂ E)

/-- Coordinates of a coinduced vector on a complementary subalgebra. -/
def complementRestriction (h : IsCompl Q.toSubmodule N.toSubmodule)
    (ρ : U Q →ₐ[ℂ] Module.End ℂ E) :
    leftEquivariantMaps Q.incl ρ ≃ₗ[ℂ] (U N →ₗ[ℂ] E) := by
  let r := restrictToIntersection Q N ρ
  have hr := pbwCoinductionIntersection ℂ 𝔤 E Q N ρ h.sup_eq_top
  refine LinearEquiv.ofBijective ((Submodule.subtype _).comp r) ⟨?_, ?_⟩
  · exact Subtype.val_injective.comp hr.1
  · intro f
    have hf : ∀ x : U ↥(Q ⊓ N), ∀ y : U N,
        f (LieEnvelopingEquiv.map (LieSubalgebra.inclusion (inf_le_right : Q ⊓ N ≤ N)) x * y) =
          (ρ.comp (LieEnvelopingEquiv.map
            (LieSubalgebra.inclusion (inf_le_left : Q ⊓ N ≤ Q)))) x (f y) := by
      intro x y
      obtain ⟨c, rfl⟩ := scalar_of_disjoint h.disjoint x
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]
      rfl
    obtain ⟨g, hg⟩ := hr.2 ⟨f, hf⟩
    exact ⟨g, congrArg Subtype.val hg⟩

@[simp] theorem complementRestriction_apply (f : leftEquivariantMaps Q.incl ρ) (x : U N) :
    complementRestriction h ρ f x = f.val (LieEnvelopingEquiv.map N.incl x) := rfl

@[simp] theorem complementRestriction_symm_apply (f : U N →ₗ[ℂ] E) (x : U N) :
    ((complementRestriction h ρ).symm f).val (LieEnvelopingEquiv.map N.incl x) = f x :=
  congrArg (fun g : U N →ₗ[ℂ] E => g x) ((complementRestriction h ρ).apply_symm_apply f)

variable (σ : U Q →ₐ[ℂ] Module.End ℂ F)

/-- Apply any linear coefficient map in complementary coordinates. This uses
no compatibility with the actions of the parabolic on the two coefficients. -/
def complementLift (h : IsCompl Q.toSubmodule N.toSubmodule) (ρ : U Q →ₐ[ℂ] Module.End ℂ E)
    (σ : U Q →ₐ[ℂ] Module.End ℂ F) (s : E →ₗ[ℂ] F) :
    leftEquivariantMaps Q.incl ρ →ₗ[ℂ] leftEquivariantMaps Q.incl σ :=
  (complementRestriction h σ).symm.toLinearMap.comp
    ((LinearMap.llcomp ℂ (U N) E F s).comp (complementRestriction h ρ).toLinearMap)

@[simp] theorem complementLift_apply (s : E →ₗ[ℂ] F) (f : leftEquivariantMaps Q.incl ρ)
    (x : U N) :
    (complementLift h ρ σ s f).val (LieEnvelopingEquiv.map N.incl x) =
      s (f.val (LieEnvelopingEquiv.map N.incl x)) := by
  simp [complementLift]

theorem complementLift_section (s : E →ₗ[ℂ] F) (q : F →ₗ[ℂ] E)
    (hq : ∀ a y, q (σ a y) = ρ a (q y)) (hs : ∀ x, q (s x) = x)
    (f : leftEquivariantMaps Q.incl ρ) (x : U 𝔤) :
    q ((complementLift h ρ σ s f).val x) = f.val x := by
  let g := complementLift h ρ σ s f
  let t : leftEquivariantMaps Q.incl ρ := ⟨q.comp g.val, by
    intro a y
    simp only [LinearMap.comp_apply, g.prop a y, hq]⟩
  have ht : t = f := by
    apply (complementRestriction h ρ).injective
    ext y
    simp [t, g, hs]
  exact congrArg (fun u : leftEquivariantMaps Q.incl ρ => u.val x) ht

end Langlands.Algebra.UniversalEnveloping
