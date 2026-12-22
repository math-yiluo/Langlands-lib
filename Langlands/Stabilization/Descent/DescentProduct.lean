import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Descent on an orthogonal sum of split components -/

noncomputable section

namespace Langlands.Stabilization.Descent

open GMFamily Submodule

/-- The local factor in MW VI.6.10 (10) splits over places. The associated
intersection is computed summand by summand, as is the spanning condition. -/
def DescentProductStatement : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (P R L : ι → Submodule ℝ E),
    Pairwise (fun i j => P i ⟂ P j) → iSup P = ⊤ →
    (∀ i, R i ≤ P i) → (∀ i, L i ≤ P i) →
    (iSup R ⊓ iSup L = ⨆ i, R i ⊓ L i) ∧
    (iSup R ⊔ iSup L = ⊤ ↔ ∀ i, R i ⊔ L i = P i) ∧
    dDescent (iSup R) (iSup R ⊓ iSup L) ⊤ (iSup L) =
      ∏ i, dDescent (R i) (R i ⊓ L i) (P i) (L i)

end Langlands.Stabilization.Descent
