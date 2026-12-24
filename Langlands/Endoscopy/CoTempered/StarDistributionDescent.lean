import Langlands.Endoscopy.Packet.DividedTransfer
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A Jacquet operator on functions of matched tests -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet
universe u v w b

namespace StarDistributionDescent
variable {X : Type u} {Y : Type v} {U : Type w} {R : Type b}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-- The full family of pairings, regarded as one function-valued bilinear map. -/
def tensor (pair : R → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ) : X →ₗ[ℂ] Y →ₗ[ℂ] R → ℂ where
  toFun x := LinearMap.pi fun j => pair j x
  map_add' x y := by ext z j; exact LinearMap.congr_fun (map_add (pair j) x y) z
  map_smul' c x := by ext z j; exact LinearMap.congr_fun (map_smul (pair j) c x) z

/-- A common finite expansion for the two Jacquet operations on each finite
family of irreducible characters and stable tensors. -/
def Descent (F : Module.End ℂ X) (G : Module.End ℂ Y) (J : Module.End ℂ (U →₀ ℂ))
    (eval : R → (U →₀ ℂ) →ₗ[ℂ] ℂ) (pair : R → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ j (s : Finset U) (t : Finset (X × Y)),
    ∃ (n : ℕ) (q : Fin n → R) (c : Fin n → ℂ),
      (∀ p ∈ s, eval j (J (Finsupp.single p 1)) = ∑ l, c l * eval (q l) (Finsupp.single p 1)) ∧
      ∀ p ∈ t, pair j (F p.1) p.2 + pair j p.1 (G p.2) = ∑ l, c l * pair (q l) p.1 p.2

end StarDistributionDescent

/-- Finite descent induces a common Jacquet action on functions of tests. -/
def StarDistributionDescentStatement : Prop :=
  ∀ {X : Type u} {Y : Type v} {U : Type w} {R : Type b}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℂ (U →₀ ℂ)}
    {eval : R → (U →₀ ℂ) →ₗ[ℂ] ℂ} {pair : R → X →ₗ[ℂ] Y →ₗ[ℂ] ℂ},
    StarDistributionDescent.Descent F G J eval pair →
    ∃ K : Module.End ℂ (R → ℂ), (∀ a, K (LinearMap.pi eval a) = LinearMap.pi eval (J a)) ∧
      DividedTransfer.Compatible F G K (StarDistributionDescent.tensor pair)

end Langlands.Endoscopy.CoTempered
