import Langlands.Endoscopy.CoTempered.MixedSign
import Langlands.Endoscopy.CoTempered.DiagramGamma
import Langlands.Endoscopy.Parameter.ConjugateDualityPairing
import Langlands.Endoscopy.ArthurGammaSign
import Langlands.LocalFactor.WeilDeligneCorrectionSubquotientProof

/-! # The quotient of the two normalizers of the mixed comparison -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Matrix Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open CommonClosureWeilDeligne Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u

namespace MixedSign
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (lift : Option (QuadraticWeilLift F E)) {a b : ℕ}

/-- Conjugation by the chosen lift preserves the Artin norm. -/
theorem normCharacter_weilAction (w : weilSubgroup F E) :
    normCharacter F E ((MainDiagram.weilAction lift).c w) = normCharacter F E w := by
  cases lift with
  | none => rfl
  | some t => exact t.norm_action w

/-- Conjugation by the chosen lift preserves the diagonal element of the Artin norm. -/
theorem diagonal_weilAction (w : weilSubgroup F E) :
    (artinNorm F E).diagonal ((MainDiagram.weilAction lift).c w) = (artinNorm F E).diagonal w := by
  cases lift with
  | none => rfl
  | some t => exact t.diagonal_action w

/-- A block with a parity is conjugate self-dual for the conjugation of the lift, extended
trivially to both copies of `SL₂`. -/
theorem isConjugateSelfDual_of_hasParity {A : ARep nonarchimedean (weilSubgroup F E) a} {ε : ℂ}
    (h : HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) A.val ε) :
    IsConjugateSelfDual (((MainDiagram.weilAction lift).prodTrivial SL₂).prodTrivial SL₂)
      A.val := by
  obtain ⟨_, B, hB, _⟩ := h
  obtain ⟨J, hJ⟩ := (conjugateDualityPairing _ _ _ _).mpr ⟨B, hB⟩
  exact ⟨J, fun g => by cases lift <;> exact hJ g⟩

/-- Interchanging the two copies of `SL₂` preserves conjugate self-duality. -/
theorem isConjugateSelfDual_swapRep {D : ConjugationData (weilSubgroup F E)}
    {A : ARep nonarchimedean (weilSubgroup F E) a}
    (h : IsConjugateSelfDual ((D.prodTrivial SL₂).prodTrivial SL₂) A.val) :
    IsConjugateSelfDual ((D.prodTrivial SL₂).prodTrivial SL₂) (swapRep A).val := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨J, fun ⟨⟨w, d⟩, r⟩ => hJ ((w, r), d)⟩

/-- The diagonal restriction preserves conjugate self-duality. -/
theorem isConjugateSelfDual_diagonalA {D : ConjugationData (weilSubgroup F E)}
    {A : ARep nonarchimedean (weilSubgroup F E) a}
    (h : IsConjugateSelfDual ((D.prodTrivial SL₂).prodTrivial SL₂) A.val) :
    IsConjugateSelfDual ((D.prodTrivial SL₂).prodTrivial SL₂) (diagonalA A).val := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨J, fun ⟨⟨w, _⟩, r⟩ => hJ ((w, r), r)⟩

/-- Conjugation by the lift preserves conjugate self-duality. -/
theorem isConjugateSelfDual_conjRep {A : ARep nonarchimedean (weilSubgroup F E) a}
    (h : IsConjugateSelfDual (((MainDiagram.weilAction lift).prodTrivial SL₂).prodTrivial SL₂)
      A.val) :
    IsConjugateSelfDual (((MainDiagram.weilAction lift).prodTrivial SL₂).prodTrivial SL₂)
      (MixedCross.conjRep lift A).val := by
  cases lift with
  | none => exact h
  | some s =>
    obtain ⟨J, hJ⟩ := h
    exact ⟨J, fun g => hJ (s.aData.c g)⟩

/-- The associated L-representation of a conjugate self-dual block is conjugate self-dual. -/
theorem isConjugateSelfDual_associatedArtinRep {A : ARep nonarchimedean (weilSubgroup F E) a}
    (h : IsConjugateSelfDual (((MainDiagram.weilAction lift).prodTrivial SL₂).prodTrivial SL₂)
      A.val) :
    IsConjugateSelfDual ((MainDiagram.weilAction lift).prodTrivial SL₂)
      (associatedArtinRep A).val := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨J, ?_⟩
  rintro ⟨w, d⟩
  change J.val * (A.val ((w, d), (artinNorm F E).diagonal w)).val =
    (((A.val (((MainDiagram.weilAction lift).c w, d),
      (artinNorm F E).diagonal ((MainDiagram.weilAction lift).c w)))⁻¹).val)ᵀ * J.val
  rw [diagonal_weilAction]
  exact hJ ((w, d), (artinNorm F E).diagonal w)

/-- The tensor product of two conjugate self-dual L-representations carries an invariant
pairing for the conjugation of the lift. -/
theorem nonempty_conjugatePairing_tensorL (X : LRep nonarchimedean (weilSubgroup F E) a)
    (Y : LRep nonarchimedean (weilSubgroup F E) b)
    (hX : IsConjugateSelfDual ((MainDiagram.weilAction lift).prodTrivial SL₂) X.val)
    (hY : IsConjugateSelfDual ((MainDiagram.weilAction lift).prodTrivial SL₂) Y.val) :
    Nonempty (ConjugatePairing.{u,u} F E (MainDiagram.weilAction lift).c (tensorL X Y)) := by
  apply (invariantPairing_iff (MainDiagram.weilAction lift) (tensorL X Y)).mp
  apply (conjugateDualityPairing _ _ _ _).mp
  obtain ⟨J, hJ⟩ := hX
  obtain ⟨K, hK⟩ := hY
  refine ⟨tensorGL (J, K), fun t => ?_⟩
  change tensorMatrix J.val K.val * tensorMatrix (X.val t).val (Y.val t).val =
    (tensorMatrix ((X.val (((MainDiagram.weilAction lift).prodTrivial SL₂).c t))⁻¹).val
      ((Y.val (((MainDiagram.weilAction lift).prodTrivial SL₂).c t))⁻¹).val)ᵀ *
        tensorMatrix J.val K.val
  rw [← tensorMatrix_mul, tensorMatrix_transpose, ← tensorMatrix_mul, hJ, hK]

/-- The interchanged block and the diagonal restriction, both conjugated by the lift, have
the same restriction along the diagonal `SL₂`. -/
theorem artinLambda_conjRep_swapRep (A : ARep nonarchimedean (weilSubgroup F E) a) :
    artinLambda F E (associatedArtinRep (MixedCross.conjRep lift (swapRep A))) =
      artinLambda F E (associatedArtinRep (MixedCross.conjRep lift (diagonalA A))) := by
  cases lift <;> rfl

variable (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) {n : ℕ} {d : Fin n → ℕ}
  (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n)

/-- The quotient of the normalizer at the diagonal restriction by the normalizer at the
interchanged block is the transition of the family at `k`. -/
theorem normalizer_div_normalizer (z : ℂ) :
    normalizer lift ψ μ X k (diagonalA (X k)) z / normalizer lift ψ μ X k (swapRep (X k)) z =
      MixedCross.transition lift ψ μ X k z := by
  unfold MixedCross.transition normalizer
  rw [inv_div_inv, ← Finset.prod_div_distrib]

/-- AGIKMS Lemma 1.7.3 applied to the pairs of Proposition 4.5.2: when every block has a
parity, the transition at `k` extends holomorphically to `0` with value `1` or `-1`. -/
theorem transition_extendsAtZero {ε : ℂ}
    (hpar : ∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ExtendsAtZero (MixedCross.transition lift ψ μ X k) c := by
  have hself (j : Fin n) := isConjugateSelfDual_of_hasParity lift (hpar j)
  let C : ∀ j, LRep nonarchimedean (weilSubgroup F E) (d j) := fun j =>
    associatedArtinRep (swapRep (X j))
  let B := associatedArtinRep (MixedCross.conjRep lift (swapRep (X k)))
  let B' := associatedArtinRep (MixedCross.conjRep lift (diagonalA (X k)))
  have hC (j : Fin n) : IsConjugateSelfDual ((MainDiagram.weilAction lift).prodTrivial SL₂)
      (C j).val :=
    isConjugateSelfDual_associatedArtinRep lift (isConjugateSelfDual_swapRep (hself j))
  have hB : IsConjugateSelfDual ((MainDiagram.weilAction lift).prodTrivial SL₂) B.val :=
    isConjugateSelfDual_associatedArtinRep lift
      (isConjugateSelfDual_conjRep lift (isConjugateSelfDual_swapRep (hself k)))
  have hB' : IsConjugateSelfDual ((MainDiagram.weilAction lift).prodTrivial SL₂) B'.val :=
    isConjugateSelfDual_associatedArtinRep lift
      (isConjugateSelfDual_conjRep lift (isConjugateSelfDual_diagonalA (hself k)))
  have h := normalizedGamma_product_order.{u,u} F E ψ μ wdCorrectionSubquotient gammaSign
    (MainDiagram.weilAction lift).c (normCharacter_weilAction lift) (Finset.univ.erase k)
    (d := fun j => d j * d k) (fun j => tensorL (C j) B) (fun j => tensorL (C j) B')
    (fun j _ => ⟨nonempty_conjugatePairing_tensorL lift _ _ (hC j) hB,
      nonempty_conjugatePairing_tensorL lift _ _ (hC j) hB', 1, fun w => by
        rw [one_mul, mul_one]
        change tensorGL (artinLambda F E (C j) w, artinLambda F E B w) =
          tensorGL (artinLambda F E (C j) w, artinLambda F E B' w)
        rw [artinLambda_conjRep_swapRep lift (X k)]⟩)
  refine ⟨_, ?_, h⟩
  rcases Int.even_or_odd (∑ j ∈ Finset.univ.erase k,
      (artinOrder.{u,u} F E (tensorL (C j) B) - artinOrder.{u,u} F E (tensorL (C j) B'))) with
    he | ho
  · exact Or.inl he.neg_one_zpow
  · exact Or.inr ho.neg_one_zpow

/-- The quotient of the normalizer at the diagonal restriction by the normalizer at the
interchanged block extends holomorphically to `0` with value `1` or `-1`. -/
theorem normalizer_div_extendsAtZero {ε : ℂ}
    (hpar : ∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ExtendsAtZero (fun z =>
      normalizer lift ψ μ X k (diagonalA (X k)) z / normalizer lift ψ μ X k (swapRep (X k)) z)
      c := by
  obtain ⟨c, hc, g, hg, hg0, e⟩ := transition_extendsAtZero lift ψ μ X k hpar
  refine ⟨c, hc, g, hg, hg0, ?_⟩
  filter_upwards [e] with z hz
  rw [normalizer_div_normalizer, hz]

end MixedSign

end Langlands.Endoscopy.CoTempered
