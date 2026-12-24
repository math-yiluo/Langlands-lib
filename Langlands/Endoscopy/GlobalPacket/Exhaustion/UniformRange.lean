import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProductTrace

/-! # Common range bounds for families of packet operators -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w a

/-- At fixed local range bounds, the integrated operators on a closed span
of separated tests take values in one finite-dimensional subspace. -/
def UniformRangeStatement : Prop :=
  ∀ {G I : Type} [Group G] [TopologicalSpace G] {P : UnitaryFactors.{w} G I}
    (R : P.Product) (T : Finset I) (M : ∀ i, Submodule ℂ (P.H i)),
    (∀ i ∈ T, FiniteDimensional ℂ (M i)) →
    ∃ K : Submodule ℂ R.V, FiniteDimensional ℂ K ∧
    ∀ {A : Type a} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
      (D : A →L[ℂ] (R.V →L[ℂ] R.V)) (W : Set A),
      (∀ b ∈ W, ∃ L : ∀ i, P.H i →L[ℂ] P.H i,
        R.Factors (D b) L ∧ (∀ i ∈ T, ∀ y, L i y ∈ M i) ∧
        (∀ i ∉ T, L i = 0 ∨ ∀ y, L i y = ⟪P.unit i, y⟫_ℂ • P.unit i)) →
      ∀ b ∈ closure (Submodule.span ℂ W : Set A), ∀ y, D b y ∈ K

end Langlands.Endoscopy.GlobalPacket.Exhaustion
