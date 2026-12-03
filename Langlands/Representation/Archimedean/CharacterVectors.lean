import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RepresentationTheory.Basic

/-! # The subspace on which a group acts by a prescribed character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

variable {k Z E : Type*} [Field k] [Group Z] [AddCommGroup E] [Module k E]
  (θ : Representation k Z E) (χ : Z →* kˣ)

/-- The submodule where the given group action is scalar by `χ`. -/
def characterVectors : Submodule k E where
  carrier := {e | ∀ a : Z, θ a e = (χ a : k) • e}
  zero_mem' := fun _ => by rw [map_zero, smul_zero]
  add_mem' hx hy a := by rw [map_add, hx a, hy a, smul_add]
  smul_mem' r _ hx a := by rw [map_smul, hx a, smul_comm r (χ a : k)]

@[simp] theorem mem_characterVectors (e : E) :
    e ∈ characterVectors θ χ ↔ ∀ a : Z, θ a e = (χ a : k) • e :=
  Iff.rfl

/-- An endomorphism commuting with the group action preserves the character space. -/
theorem mapsTo_characterVectors {f : Module.End k E} (hf : ∀ a : Z, θ a * f = f * θ a) :
    Set.MapsTo f (characterVectors θ χ) (characterVectors θ χ) := by
  intro e he a
  calc
    θ a (f e) = f (θ a e) := LinearMap.congr_fun (hf a) e
    _ = (χ a : k) • f e := by rw [(mem_characterVectors θ χ e).mp he a, map_smul]

variable {G : Type*} [Group G] (ρ : Representation k G E)
  (hρ : ∀ a : Z, ∀ g : G, θ a * ρ g = ρ g * θ a)

/-- Restrict a commuting group action to the character vectors. -/
def characterVectorsGroupAction : Representation k G (characterVectors θ χ) :=
  ρ.subrepresentation (characterVectors θ χ) (fun g => mapsTo_characterVectors θ χ (fun a => hρ a g))

@[simp] theorem characterVectorsGroupAction_coe (g : G) (v : characterVectors θ χ) :
    (characterVectorsGroupAction θ χ ρ hρ g v : E) = ρ g v :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra k L] (π : L →ₗ⁅k⁆ Module.End k E)
  (hπ : ∀ a : Z, ∀ x : L, θ a * π x = π x * θ a)

/-- Restrict a commuting Lie algebra action to the character vectors. -/
def characterVectorsLieAction : L →ₗ⁅k⁆ Module.End k (characterVectors θ χ) where
  toFun x := (π x).restrict (mapsTo_characterVectors θ χ (fun a => hπ a x))
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change π (x + y) v.1 = π x v.1 + π y v.1
    rw [map_add, LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change π (c • x) v.1 = c • π x v.1
    rw [map_smul, LinearMap.smul_apply]
  map_lie' {x y} := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change π ⁅x, y⁆ v.1 = π x (π y v.1) - π y (π x v.1)
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply]
    rfl

@[simp] theorem characterVectorsLieAction_coe (x : L) (v : characterVectors θ χ) :
    (characterVectorsLieAction θ χ π hπ x v : E) = π x v :=
  rfl

end Langlands.Archimedean
