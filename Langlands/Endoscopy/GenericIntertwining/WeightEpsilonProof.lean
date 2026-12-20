import Langlands.Endoscopy.GenericIntertwining.WeightEpsilon
import Langlands.WeilDeligne.DirectSumReindex
import Langlands.Correspondence.ArithmeticEpsilonDirectSum

/-! # Epsilon multiplicativity for an arbitrary finite weight decomposition -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open CommonClosureWeilDeligne CommonClosureGamma NonabelianSystem

universe u v i

/-- A pair with zero carrier is equivalent to its own binary sum. -/
private noncomputable def doubleZero {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} (A : Pair.{u,v} F E) [Subsingleton A] :
    WeilDeligneRepresentation.Equiv A (WeilDeligneRepresentation.sum A A) := by
  letI : Subsingleton (WeilDeligneRepresentation.sum A A) :=
    inferInstanceAs (Subsingleton (A × A))
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton _ _)
    (fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _),
    LinearMap.ext fun _ => Subsingleton.elim _ _⟩

theorem weightEpsilon : WeightEpsilonStatement.{u,v,i} := by
  intro p _ F e ε hε E ψ μ A hA ι _ B hB iso Φ s
  cases hn : Fintype.card ι with
  | zero =>
    let _ := Fintype.card_eq_zero_iff.mp hn
    let _ : Subsingleton A := ⟨fun x y => by
      apply iso.representationEquiv.injective
      apply DirectSum.ext
      intro j
      exact isEmptyElim j⟩
    have he := conditionalEpsilonValue_eq_of_equiv F e ε hε E ψ μ hA
      (PairBlock.sum_isContinuous F E A A hA hA) (doubleZero A) Φ s
    rw [conditionalEpsilonValue_sum F e ε hε E ψ μ A A hA hA] at he
    rw [Fintype.prod_empty]
    exact mul_left_cancel (he.symm.trans (mul_one _).symm)
  | succ n =>
    let j := (Fintype.equivFinOfCardEq hn).symm
    let C := fun i : Fin (n + 1) => B (j i)
    have hC := directSum_isContinuous F E C fun i => hB (j i)
    have iso' := iso.trans (WeilDeligneRepresentation.directSumReindexEquiv j B)
    rw [conditionalEpsilonValue_eq_of_equiv F e ε hε E ψ μ hA hC iso' Φ s,
      ← j.prod_comp (fun i => conditionalEpsilonValue F e ε hε E ψ μ (B i) (hB i) Φ s)]
    exact prod_of_directSum F E
      (fun X hX => conditionalEpsilonValue F e ε hε E ψ μ X hX Φ s)
      (fun _ _ f => conditionalEpsilonValue_eq_of_equiv F e ε hε E ψ μ _ _ f Φ s)
      (fun X Y hX hY => conditionalEpsilonValue_sum F e ε hε E ψ μ X Y hX hY Φ s)
      C (fun i => hB (j i)) hC

end Langlands.Endoscopy.GenericIntertwining
