import Langlands.Endoscopy.Archimedean.TwistedCenterAction
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Normalizing the central shift in the twisted spectral parameter space -/

noncomputable section
open Langlands.RealReductive Langlands.Algebra.LieEnvelopingEquiv
open scoped TensorProduct

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe d u v

section
variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]

/-- Linear forms on the abelianization, viewed on the full Lie algebra. -/
def centralDual : Submodule ℂ (Module.Dual ℂ L) where
  carrier := {η | ∀ X Y : L, η ⁅X, Y⁆ = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {η μ} h k X Y => by simp [h X Y, k X Y]
  smul_mem' := fun c η h X Y => by simp [h X Y]

variable {L}

/-- The inverse dual action, given by precomposition. -/
def centralPullback (E : L ≃ₗ⁅ℂ⁆ L) : Module.End ℂ (centralDual L) where
  toFun η := ⟨η.val.comp E.toLinearEquiv.toLinearMap, fun X Y => by
    change η.val (E ⁅X, Y⁆) = 0
    rw [E.map_lie]; exact η.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Solve the difference equation in the image of the difference operator. -/
def IsCentralShift (E : L ≃ₗ⁅ℂ⁆ L) (η δ : centralDual L) : Prop :=
  δ ∈ LinearMap.range (centralPullback E - 1) ∧ (centralPullback E - 1) δ = η

end

/-- Finite order on the group center suffices to normalize the shift. Only
triviality on the identity component of the fixed center is needed. -/
def CentralShiftStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {D : Type v} (B : TwistedSpace G D) (p : D) (A : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
      IsTwistedDifferential R B p A →
      (∀ F : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ R.complexLieAlgebra,
        center (enveloping F) = center (enveloping (complex A)) →
        centralPullback F = centralPullback (complex A)) ∧
      ∀ n : ℕ, 0 < n → (∀ z ∈ Subgroup.center G, (B.ad p)^[n] z = z) →
        (centralPullback (complex A)) ^ n = 1 ∧
        ∀ (ω : G →* ℂ), (∀ z ∈ connectedComponentIn {z | z ∈ Subgroup.center G ∧ B.ad p z = z} 1,
          ω z = 1) → ∀ η : centralDual R.complexLieAlgebra,
          (∀ X : R.lieAlgebra, HasDerivAt (fun t : ℝ => ω (R.exp (t • X)))
            (η.val ((1 : ℂ) ⊗ₜ[ℝ] X)) 0) →
          ∃! δ, IsCentralShift (complex A) η δ

end Langlands.Endoscopy.Archimedean
