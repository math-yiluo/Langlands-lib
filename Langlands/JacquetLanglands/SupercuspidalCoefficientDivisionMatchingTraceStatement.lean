import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingStatement
import Langlands.JacquetLanglands.JacquetLanglandsMatchingTraceStatement

/-! # Matching cutoff coefficients of a supercuspidal Jacquet–Langlands pair, with their traces

The matching of `SupercuspidalCoefficientDivisionMatchingStatement`, with the character relation
of the pair on the two matched cutoff coefficients. See
`SupercuspidalCoefficientDivisionMatchingTraceStatement.md`. -/

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis
open Langlands.BaseChange (HasVanishingConstantTerms)

/-- For a square-integrable supercuspidal representation `π` of `GL_n(F)` and its
Jacquet–Langlands partner `τ` on the units of a central division algebra, there is one nonzero
rescaling `a` such that, whenever `ℓ(v) = k(w)`, the determinant cutoff `f` of the inverse
coefficient of `(v, ℓ)` and `a` times the reduced-norm cutoff of the inverse coefficient of
`(w, k)` match, `f` has vanishing constant terms, and the traces of the pair on them satisfy the
character relation `tr π(f) = (-1)^(n-1) tr τ(f')`. -/
def SupercuspidalCoefficientDivisionMatchingTraceStatement.{u, uV, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (D : Type u) [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
    (n : ℕ) (hn : 0 < n),
    haveI := Langlands.JacquetLanglands.isTopologicalRing F D
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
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
        HasVanishingConstantTerms (f : G → ℂ) ∧ AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ) ∧
          Character.distribution μ π h.isAdmissible f =
            (-1) ^ (n - 1) * Character.distribution ν τ h.isAdmissible_right f'

end Langlands.JacquetLanglands
