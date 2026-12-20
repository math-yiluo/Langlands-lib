import Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement
import Langlands.Endoscopy.Generic.Strong
import Langlands.BaseChange.ExternalTensorTwistedCharacter

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Whittaker

universe g v y h m b j x u r s t

/-- A cycle of identical generic blocks has a Whittaker line. For the
whole Levi, restricting along the residual axis identifies the Whittaker
space up to a choice of nonzero functionals on the other axes. -/
def LeviGenericMemberStatement : Prop :=
  (∀ {G : Type g} [Group G] (N : Subgroup G) (χ : N →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (ω : functionals N χ π), ω ≠ 0 → (∀ ℓ : functionals N χ π, ∃ c : ℂ, ℓ = c • ω) →
    ∀ (n : ℕ) {X : Type y} [AddCommGroup X] [Module ℂ X]
      (ρ : Representation ℂ (Fin (n + 1) → G) X),
      Nonempty (ρ.Equiv (FiniteTensor.external (fun _ : Fin (n + 1) => π))) →
      Module.finrank ℂ (functionals (cycleSubgroup N n) (cycleCharacter N n χ) ρ) = 1) ∧
  ∀ {M : Type h} [Group M] {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι)
    {H : ι → Type m} [∀ i, Group (H i)] (α : M ≃* (∀ i, H i))
    (U : Subgroup M) (χ : U →* ℂˣ) (N : ∀ i, Subgroup (H i))
    (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U),
    (∀ i n, α (axis i n) = Pi.mulSingle i (n : H i)) →
    (∀ i n, χ (axis i n) = ψ i n) → (∀ u : U, ∀ i, α u i ∈ N i) →
    ∀ {J : Type j} {X : J → Type x} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
      (π : ∀ a, Representation ℂ M (X a))
      {V : J → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i)),
      (∀ a, Nonempty ((π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom))) →
      (∀ a i, i ≠ r → Module.finrank ℂ (functionals (N i) (ψ i) (ρ a i)) = 1) →
    ∀ {R : Type u} [Group R] (β : H r ≃* R) (U₀ : Subgroup R) (χ₀ : U₀ →* ℂˣ)
      (axis₀ : U₀ →* N r), (∀ u, β (axis₀ u) = (u : R)) →
      (∀ u, ψ r (axis₀ u) = χ₀ u) → (∀ n : N r, β n ∈ U₀) →
    ∀ {W : J → Type r} [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
      (σ : ∀ a, Representation ℂ R (W a)),
      (∀ a, Nonempty ((ρ a r).Equiv ((σ a).comp β.toMonoidHom))) →
      (∀ a, Nonempty (functionals U χ (π a) ≃ₗ[ℂ] functionals U₀ χ₀ (σ a))) ∧
      ∀ {S : Type s} (label : J → S → ℂ), Generic.SmoothStrong U₀ χ₀ σ label →
        ∀ {T : Type t} (q : T → S),
        Generic.SmoothStrong U χ π (fun a z => label a (q z))

end Langlands.Endoscopy.Tempered
