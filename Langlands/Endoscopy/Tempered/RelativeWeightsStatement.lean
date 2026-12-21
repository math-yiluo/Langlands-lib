import Langlands.Endoscopy.Tempered.WeightFiltrationStatement

/-! # Weights on a ground-field Lie algebra of extension-field matrices -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

/-- The natural grading over the extension controls the trace annihilators
and commutator lifts in the Lie algebra over the base. -/
def RelativeWeightsStatement : Prop :=
  ∀ {F E ι : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (L : Submodule F (Matrix ι ι E)) (t : E →ₗ[F] F),
    (∀ z ∈ L, ∀ y ∈ L, z * y - y * z ∈ L) →
    (∀ z ∈ L, (∀ y ∈ L, t (z * y).trace = 0) → z = 0) →
    ∀ x h f : L, IsNilpotent x.val → x.val * f.val - f.val * x.val = h.val →
    h.val * x.val - x.val * h.val = (2 : F) • x.val →
    h.val * f.val - f.val * h.val = -((2 : F) • f.val) →
    let W := fun j : ℤ => Module.End.eigenspace h.val.mulVecLin (j : E)
    (⨆ i, W i) = ⊤ ∧ iSupIndep W ∧ x.val ∈ weightMaps W 2 ∧
    (∀ k : ℤ, ∀ z ∈ L, z ∈ weightMaps W k ↔
      ∀ y ∈ L, y ∈ weightMaps W (1 - k) → t (z * y).trace = 0) ∧
    ∀ k : ℤ, 0 < k → ∀ z ∈ L, z ∈ weightMaps W k →
      ∃ y ∈ L, y ∈ weightMaps W (k - 2) ∧ x.val * y - y * x.val = z

end Langlands.Endoscopy.Tempered
