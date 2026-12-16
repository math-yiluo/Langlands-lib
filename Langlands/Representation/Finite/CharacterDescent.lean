import Langlands.Representation.Finite.CharacterTrace
import Mathlib.RepresentationTheory.Invariants

/-! # Pullback of character spaces along a group surjection -/

namespace Langlands.FiniteCharacter

universe w u u' u'' v v' v''

variable {K : Type w} [Field K] {G : Type u} [Group G] {H : Type u'} [Group H]
  {V : Type v} [AddCommGroup V] [Module K V] {W : Type v'} [AddCommGroup W] [Module K W]

/-- The image of an equivariant injection consists exactly of the kernel-invariants. -/
structure IsInvariantPullback (q : H →* G) (ρ : Representation K G V)
    (τ : Representation K H W) (j : V →ₗ[K] W) : Prop where
  surjective : Function.Surjective q
  injective : Function.Injective j
  equivariant : ∀ h v, j (ρ (q h) v) = τ h (j v)
  range_eq : LinearMap.range j = Representation.invariants (τ.comp q.ker.subtype)

/-- The linear map induced on simultaneous character spaces by pullback. -/
def IsInvariantPullback.pull {q : H →* G} {ρ : Representation K G V}
    {τ : Representation K H W} {j : V →ₗ[K] W} (D : IsInvariantPullback q ρ τ j)
    (χ : G →* Kˣ) : space ρ χ →ₗ[K] space τ (χ.comp q) :=
  (j.comp (space ρ χ).subtype).codRestrict _ fun v =>
    LieKolchin.mem_weightSpace.mpr fun h => by
      change τ h (j v) = (χ (q h) : K) • j v
      rw [← D.equivariant, LieKolchin.mem_weightSpace.mp v.property (q h), map_smul]

/-- Character pullback is an equivalence, intertwines the induced automorphisms
and composes along towers of surjections. -/
def CharacterDescentStatement : Prop :=
  ∀ (K : Type w) [Field K] (G : Type u) [Group G] (H : Type u') [Group H]
    (V : Type v) [AddCommGroup V] [Module K V] (W : Type v') [AddCommGroup W] [Module K W]
    (q : H →* G) (ρ : Representation K G V) (τ : Representation K H W)
    (j : V →ₗ[K] W) (D : IsInvariantPullback q ρ τ j) (χ : G →* Kˣ),
    (∃! e : space ρ χ ≃ₗ[K] space τ (χ.comp q), e.toLinearMap = D.pull χ) ∧
    (∀ (σ : G ≃* G) (δ : H ≃* H) (F : V ≃ₗ[K] V) (E : W ≃ₗ[K] W)
        (hq : ∀ h, q (δ h) = σ (q h)) (hχ : ∀ g, χ (σ g) = χ g)
        (hF : ∀ g v, F (ρ g v) = ρ (σ g) (F v))
        (hE : ∀ h w, E (τ h w) = τ (δ h) (E w)),
      (∀ v, j (F v) = E (j v)) → ∀ v,
        D.pull χ (restrict ρ χ σ F hχ hF v) =
          restrict τ (χ.comp q) δ E (fun h => (congrArg χ (hq h)).trans (hχ _)) hE
            (D.pull χ v)) ∧
    (∀ (L : Type u'') [Group L] (U : Type v'') [AddCommGroup U] [Module K U]
        (r : L →* H) (υ : Representation K L U) (k : W →ₗ[K] U)
        (D' : IsInvariantPullback r τ υ k),
      ∃ C : IsInvariantPullback (q.comp r) ρ υ (k.comp j),
        C.pull χ = (D'.pull (χ.comp q)).comp (D.pull χ))

end Langlands.FiniteCharacter
