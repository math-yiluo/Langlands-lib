import Langlands.Global.RankinSelberg.EqualAnalyticThetaBound

/-! # Uniform summable domination in a torus chamber -/

noncomputable section

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic
  Automorphic.CuspidalWhittaker NumberField

universe u

/-- Apply the archimedean diagonal with entries `exp (x i)` and then the
adelic linear substitution `q` to a principal row. -/
def chamberRow {k : Type u} [Field k] [NumberField k] {n : ℕ}
    (x : Fin n → ℝ) (q : AdelicGL k n) (C : RatRow k n) : RowVector k n :=
  ratRow k n C * (AdelicGL.ofInfinite k n (torInf k n x) * q : AdelicGL k n).val

/-- A contraction on a nonzero coordinate costs at most a fixed power of
the expansion on another (possibly the same) nonzero coordinate. -/
def controlledWeights {k : Type u} [Field k] {n : ℕ} (A : ℝ) (D : ℕ)
    (x : Fin n → ℝ) (C : Matrix (Fin 1) (Fin n) k) : Prop :=
  ∀ i, C 0 i ≠ 0 → ∃ j, C 0 j ≠ 0 ∧ Real.exp (-x i) ≤ A * (1 + Real.exp (x j)) ^ D

/-- A common summable majorant on rational rows for all chamber parameters
and compact translates satisfying the weight condition on contributing rows. -/
def ChamberMajorantStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k] {n : ℕ}
    {Ψ : RowVector k n → ℂ}, IsRowDominated k n Ψ →
    ∀ {Q : Set (AdelicGL k n)}, IsCompact Q →
    ∀ (A : ℝ), 0 ≤ A → ∀ (D : ℕ),
    ∃ b : RatRow k n → ℝ, Summable b ∧ (∀ C, 0 ≤ b C) ∧
      ∀ (x : Fin n → ℝ) (q : AdelicGL k n), q ∈ Q → ∀ C,
        (Ψ (chamberRow x q C) ≠ 0 → controlledWeights A D x C) →
          ‖Ψ (chamberRow x q C)‖ ≤ b C

end Langlands.Endoscopy.LieGlobal
