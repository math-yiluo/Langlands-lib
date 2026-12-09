import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy

/-! # Holomorphy of normalized cuspidal block swaps at finite places -/

noncomputable section

universe uF uP uQ

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.CompletionPadic HarmonicAnalysis NormalizedIntertwining
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- The cuspidal two-block case of Mœglin–Waldspurger, Proposition I.10, at finite
places. Given the normalized cocycle and tempered holomorphy, each pair of actual
local components has a normalized swap holomorphic with nonzero values on a
half-plane containing the closed right half-plane. -/
def CuspidalFiniteBlockSwapHolomorphyStatement : Prop :=
  NormalizedCocycleStatement.{uF, uF} →
  TemperedHolomorphyStatement.{uF, uF} →
  ∀ (F : Type uF) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r t : ℕ) (T : CuspidalOperatorRealization F r) (T' : CuspidalOperatorRealization F t),
    HasUnitaryCentralCharacter T → HasUnitaryCentralCharacter T' →
  ∀ (P : CuspidalSpectralPresentation.{uF, uP} T)
    (P' : CuspidalSpectralPresentation.{uF, uQ} T') (v : FinitePlace F)
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible)
    (hI' : (P'.localComponent v).IsIrreducible) (hA' : (P'.localComponent v).IsAdmissible),
    let K := padicField v
    letI := K.canonicalTopologicalData.topology
    ∀ (ψ : UnitaryAdditiveCharacter K.Carrier)
      (ν : LocalFactor.PadicAbelian.SelfDualHaar K.canonicalTopologicalData ψ),
      let ρ := ((P.localComponent v).padicObject hI hA).obj
      let ρ' := ((P'.localComponent v).padicObject hI' hA').obj
      let B := Shahidi.twoBlocks (r + 1) (t + 1) (Nat.succ_pos r) (Nat.succ_pos t)
      let π : Blocks.{uF, uF} K.canonicalTopologicalData B :=
        Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t) ρ ρ'
      let τ : Equiv.Perm (Fin B.length) := Equiv.swap (0 : Fin 2) 1
      ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, -ε < z.re →
        IsNormalizedHolomorphicAt K ψ ν τ π (balancedTwoBlockParameter z) ∧
          ∀ A, IsNormalizedValue K ψ ν τ π (balancedTwoBlockParameter z) A → A ≠ 0

end Langlands.Automorphic
