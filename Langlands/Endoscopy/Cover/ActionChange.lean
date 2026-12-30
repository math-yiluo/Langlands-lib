import Langlands.Endoscopy.Cover.CentralDefect

/-! # Changing the Galois action on a common dual torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Multiplicative

universe u

/-- Transport on pairs using the difference of the actions on the common
lattice and the inclusion of the smaller coroot lattice. -/
def TransportsPairs {Γ Y N M : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup Y] [AddCommGroup N] [AddCommGroup M]
    {ρ ρ' : Representation ℤ Γ Y} {τ : Representation ℤ Γ N} {τ' : Representation ℤ Γ M}
    (f : τ.IntertwiningMap ρ) (g : τ'.IntertwiningMap ρ')
    (R : HyperCocycle f →ₜ* HyperCocycle g) : Prop :=
  ∀ p, (∀ σ δ y n, f n = ρ' σ⁻¹ y - ρ σ⁻¹ y →
      TwoCocycle.eval ρ' (HyperCocycle.fst g (R p)) (σ,δ) (ofAdd y) =
        TwoCocycle.eval ρ (HyperCocycle.fst f p) (σ,δ) (ofAdd y) *
          HyperCocycle.snd f p δ (ofAdd n)) ∧
    ∀ σ m n, f n = g m → HyperCocycle.snd g (R p) σ (ofAdd m) =
      HyperCocycle.snd f p σ (ofAdd n)

/-- A finite-degree representative for the product label in §3.2. The
central factors are compared in the common dual torus for every lift. -/
def ActionChangeStatement : Prop :=
  ∀ {Γ Y N M : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [AddCommGroup Y] [AddCommGroup N] [AddCommGroup M]
    {ρ ρ' : Representation ℤ Γ Y} {τ : Representation ℤ Γ N} {τ' : Representation ℤ Γ M}
    (f : τ.IntertwiningMap ρ) (g : τ'.IntertwiningMap ρ'),
    IsLocallyConstant ρ → IsLocallyConstant ρ' → Function.Injective f.toLinearMap →
    LinearMap.range g.toLinearMap ≤ LinearMap.range f.toLinearMap →
    (∀ σ y, ρ' σ y - ρ σ y ∈ LinearMap.range f.toLinearMap) →
    ∃! R : HyperCocycle f →ₜ* HyperCocycle g,
      TransportsPairs f g R ∧
      (∀ (p : HyperCocycle f) l, IsAdjointLift p l →
        IsAdjointLift (R p) l ∧ ∀ σ δ,
          correctedFactor ρ' (HyperCocycle.fst g (R p)) l σ δ =
          correctedFactor ρ (HyperCocycle.fst f p) l σ δ) ∧
      ∀ (n : ℕ) (p : HyperCocycle f) (hp : p ^ n = 1) (a : HyperCocycle g) (ha : a ^ 2 = 1),
        (∃ h : (a * R p) ^ Nat.lcm n 2 = 1, ∀ k,
          (hyperCharacter g (a * R p) h k : ℂˣ) = (hyperCharacter g a ha k : ℂˣ) *
            (hyperCharacter f p hp (PontryaginDual.map R k) : ℂˣ)) ∧
        ∀ l x, IsAdjointLift p l → IsAdjointLift a x →
          IsAdjointLift (a * R p) (x * l) ∧ ∀ σ δ,
            correctedFactor ρ' (HyperCocycle.fst g (a * R p)) (x * l) σ δ =
            correctedFactor ρ' (HyperCocycle.fst g a) x σ δ *
            correctedFactor ρ (HyperCocycle.fst f p) l σ δ

end Langlands.Endoscopy.Cover
