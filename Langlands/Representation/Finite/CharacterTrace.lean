import Langlands.Group.LieKolchin.CommonEigenvector
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Basic

/-! # Character projectors and traces of normalizing automorphisms -/

namespace Langlands.FiniteCharacter

universe w u v

variable {K : Type w} [Field K] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module K V]

/-- Simultaneous eigenspace for a character taking values in the units of the field. -/
abbrev space (ρ : Representation K G V) (χ : G →* Kˣ) : Submodule K V :=
  LieKolchin.weightSpace ρ fun g => (χ g : K)

/-- Average with the point-counting convention, putting inversion on the operator. -/
noncomputable def projector [Fintype G] (ρ : Representation K G V) (χ : G →* Kˣ) :
    Module.End K V :=
  (Fintype.card G : K)⁻¹ • ∑ g, (χ g : K) • ρ g⁻¹

/-- Restriction of a normalizing automorphism to a stable character space. -/
def restrict (ρ : Representation K G V) (χ : G →* Kˣ)
    (σ : G ≃* G) (F : V ≃ₗ[K] V) (hχ : ∀ g, χ (σ g) = χ g)
    (hF : ∀ g v, F (ρ g v) = ρ (σ g) (F v)) : space ρ χ ≃ₗ[K] space ρ χ where
  toFun v := ⟨F v, LieKolchin.mem_weightSpace.mpr (by
    intro g
    obtain ⟨a, rfl⟩ := σ.surjective g
    rw [← hF, LieKolchin.mem_weightSpace.mp v.property a, map_smul, hχ])⟩
  invFun v := ⟨F.symm v, LieKolchin.mem_weightSpace.mpr (by
    intro g
    apply F.injective
    rw [hF, map_smul, F.apply_symm_apply, LieKolchin.mem_weightSpace.mp v.property (σ g), hχ])⟩
  left_inv v := Subtype.ext (F.symm_apply_apply v)
  right_inv v := Subtype.ext (F.apply_symm_apply v)
  map_add' v w := Subtype.ext (map_add F (v : V) (w : V))
  map_smul' c v := Subtype.ext (map_smul F c (v : V))

/-- The normalized character sum projects onto the ordinary eigenspace. The trace
of every power of a normalizing automorphism there is a weighted average of
traces on the whole representation. -/
def CharacterTraceStatement : Prop :=
  ∀ (K : Type w) [Field K] [CharZero K] (G : Type u) [Group G] [Fintype G]
    (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (χ : G →* Kˣ),
    LinearMap.IsProj (space ρ χ) (projector ρ χ) ∧
    ∀ (σ : G ≃* G) (F : V ≃ₗ[K] V) (hχ : ∀ g, χ (σ g) = χ g)
      (hF : ∀ g v, F (ρ g v) = ρ (σ g) (F v)) (n : ℕ),
      LinearMap.trace K (space ρ χ) ((restrict ρ χ σ F hχ hF).toLinearMap ^ n) =
        (∑ g, (χ g : K) * LinearMap.trace K V (F.toLinearMap ^ n * ρ g⁻¹)) /
          (Fintype.card G : K)

end Langlands.FiniteCharacter
