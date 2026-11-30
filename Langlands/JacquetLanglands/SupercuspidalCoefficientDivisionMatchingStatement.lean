import Langlands.JacquetLanglands.DivisionCutoffCoefficient
import Langlands.JacquetLanglands.DivisionMatching
import Langlands.JacquetLanglands.Relation

/-! # Matching cutoff coefficients of a local supercuspidal Jacquet–Langlands pair -/

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis
open Langlands.BaseChange (HasVanishingConstantTerms)

/-- For a square-integrable supercuspidal representation and its Jacquet–Langlands
partner on a division group, their inverse coefficients of equal value at the identity
match after the determinant and reduced-norm cutoffs and one nonzero rescaling of the
division test. The split cutoff has vanishing constant terms. -/
def SupercuspidalCoefficientDivisionMatchingStatement.{u, uV, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (D : Type u) [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
    (n : ℕ) (hn : 0 < n),
    haveI := Langlands.JacquetLanglands.isTopologicalRing F D
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    let G := GeneralLinear n F
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel Dˣ
    haveI : BorelSpace Dˣ := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure Dˣ) [ν.IsHaarMeasure]
      {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ G V) (τ : Representation ℂ Dˣ W),
      (h : IsJacquetLanglandsPair F D n π τ) → IsSquareIntegrable π →
      (hπ : GeneralLinear.IsSupercuspidal π) →
      ∃ a : ℂ, a ≠ 0 ∧ ∀ (v : V) (ℓ : SmoothDual π) (w : W) (k : SmoothDual τ),
        ℓ.val v = k.val w →
        let f := BaseChange.SupercuspidalCutoff.cutoff π ℓ.val hn hπ ℓ.2 v
        let f' := a • DivisionCutoff.cutoff F D τ h.isAdmissible_right.1 w k
        HasVanishingConstantTerms (f : G → ℂ) ∧ AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ)

end Langlands.JacquetLanglands
