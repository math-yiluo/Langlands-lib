import Langlands.Stabilization.Coefficient.Global

/-! # Finiteness for a commuting family of elliptic parameters -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter

/-- A matrix criterion for finiteness of the fixed parameters in MW I.3.3 (3)
and VI.6.5. The common Levi lifts are recorded by their images in the ambient
L-group. The representatives are separated modulo the fixed ambient centre. -/
def EllipticParametersStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {I : Type*} (D : I → EndoscopicDatum L a),
    (∀ i j, Commute (D i).s (D j).s) →
    (Set.range fun i => (D i).dual).Finite ∧
    ∀ {F : Type} [Field F] [NumberField F] (_A : ∀ i, GlobalData F (D i)),
    (∀ i, barredAutOrder (D i) ≠ 0) →
    (∀ i j (w : W), ∃ x ∈ (D i).group, x.2 = w ∧
      Commute x.1 ((D j).s * (D i).s⁻¹)) →
    (∀ i j, (D j).s * (D i).s⁻¹ ∈ fixedG L → i = j) →
    Finite I

end Langlands.Stabilization.Descent
