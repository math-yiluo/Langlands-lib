import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.RankinSelberg.AnalyticStatement
import Langlands.Representation.Whittaker.TwoBlockJacquetFunctionalExtensionStatement

/-! # Analytic two-block Jacquet functionals on the balanced line -/

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory

universe uF uV

section Flat

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (m n : ℕ)
  {V₀ V₁ : Type uV} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (π₀ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₀)
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)

/-- A flat family of Shahidi sections has the same values on the maximal
compact at every parameter. -/
def IsFlatShahidiSourceFamily
    (f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace
      (Nat.succ_pos m) (Nat.succ_pos n) z π₀ π₁) : Prop :=
  let T := F.canonicalTopologicalData
  ∀ (z : ℂ) (k : maximalCompact T (m + 1 + (n + 1))),
    T.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀ π₁ (f z) k.val =
      T.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) 0 π₀ π₁ (f 0) k.val

end Flat

set_option maxHeartbeats 1500000 in
/-- The two-block cell Jacquet integrals admit Whittaker extensions with
entire values on flat sections and a flat section of constant value one. -/
def BalancedShahidiJacquetAnalyticStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (m n : ℕ),
    let T := F.canonicalTopologicalData
    letI := T.topology
    letI := borel F.Carrier
    ∀ (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
      (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))
      (ψ : UnitaryAdditiveCharacter F.Carrier),
      RankinSelberg.IsOfWhittakerType m (standardCharacter ψ m) A.representation →
      RankinSelberg.IsOfWhittakerType n (standardCharacter ψ n) B.representation →
      ∀ (ℓ₀ : glFunctionals ψ m A.representation) (ℓ₁ : glFunctionals ψ n B.representation),
        ℓ₀.val ≠ 0 → ℓ₁.val ≠ 0 →
        ∀ (μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μ.IsAddHaarMeasure],
          let a := Nat.succ_pos m
          let b := Nat.succ_pos n
          let σ (z : ℂ) := T.shahidiTwistedPair z A.representation B.representation
          ∃ J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
              (T.shahidiSource a b z A.representation B.representation),
            (∀ (z : ℂ) (f : twoBlockCellSubmodule F m n (σ z 0) (σ z 1)),
              (J z).val f.val =
                ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
                  (twoBlockEval F m n (σ z 0) (σ z 1) f.val) X ∂μ) ∧
            (∀ f : ∀ z : ℂ, T.ShahidiSourceSpace a b z A.representation B.representation,
              IsFlatShahidiSourceFamily m n A.representation B.representation f →
              ∀ z, AnalyticAt ℂ (fun y => (J y).val (f y)) z) ∧
            ∃ f : ∀ z : ℂ, T.ShahidiSourceSpace a b z A.representation B.representation,
              IsFlatShahidiSourceFamily m n A.representation B.representation f ∧
                ∀ z, (J z).val (f z) = 1

end Langlands.NormalizedIntertwining
