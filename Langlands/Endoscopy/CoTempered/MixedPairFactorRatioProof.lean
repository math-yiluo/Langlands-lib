import Langlands.Endoscopy.CoTempered.MixedPairRenormalizationReduction
import Langlands.Endoscopy.CoTempered.MixedNormalizedRatio
import Langlands.Endoscopy.CoTempered.MixedCrossProof
import Langlands.Endoscopy.CoTempered.RowFactorRatioProof
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # The mixed pair comparison from the row factor identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure Filter _root_.Topology
open GeneralLinear NormalizedIntertwining MixedPairRenormalization MixedCross

universe u t l

namespace MixedOperators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (s : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
  {m n : ℕ} (T : ARep nonarchimedean (weilSubgroup F E) m)
  (A : ARep nonarchimedean (weilSubgroup F E) n)

/-- Parity identifies the dual Artin representation of a swapped block with the
Artin representation of its conjugate, even after tensoring with a fixed parameter. -/
private theorem dual_tensor {ε : ℂ}
    (ht : HasParity (match s with
      | none => ConjugationData.untwisted _
      | some q => q.aData) T.val ε) :
    monodromyFactor.{u,u} F E (tensorL (dualL (associatedArtinRep (swapRep T)))
      (associatedArtinRep A)) = monodromyFactor.{u,u} F E
        (tensorL (associatedArtinRep (conjRep s (swapRep T))) (associatedArtinRep A)) := by
  obtain ⟨J, hJ⟩ := MixedSign.isConjugateSelfDual_associatedArtinRep s
    (MixedSign.isConjugateSelfDual_swapRep (MixedSign.isConjugateSelfDual_of_hasParity s ht))
  let φ := associatedArtinRep (swapRep T)
  have hconj (x : LSource nonarchimedean (weilSubgroup F E)) :
      (associatedArtinRep (conjRep s (swapRep T))).val x =
        φ.val (((MainDiagram.weilAction s).prodTrivial SL₂).c x) := by
    cases s with
    | none => rfl
    | some q =>
      change (associatedArtinRep (q.conjugateA (swapRep T))).val x = _
      rw [associatedArtinRep_conjugateA]
      rfl
  apply monodromyFactor_congr F E _ _ (tensorGL (inverseTranspose m ℂ J, (1 : ComplexGL n)))
  intro x
  apply tensorGL_intertwine
  · have h : J * φ.val x = inverseTranspose m ℂ
        ((associatedArtinRep (conjRep s (swapRep T))).val x) * J := by
      rw [hconj x]
      exact Units.ext (hJ x)
    change inverseTranspose m ℂ J * inverseTranspose m ℂ (φ.val x) =
      (associatedArtinRep (conjRep s (swapRep T))).val x * inverseTranspose m ℂ J
    rw [← map_mul, h, map_mul, inverseTranspose_involutive]
  · rw [one_mul, mul_one]

/-- Inverting a cross factor puts conjugation on the fixed block. The two
infinitesimal parameters agree, so the underlying Weil epsilon terms cancel. -/
private theorem crossFactor_eq_div {ε : ℂ}
    (ht : HasParity (match s with
      | none => ConjugationData.untwisted _
      | some q => q.aData) T.val ε) (z : ℂ) :
    crossFactor ψ μ s A T z =
      monodromyFactor.{u,u} F E (tensorL (dualL (associatedArtinRep (swapRep T)))
        (associatedArtinRep (swapRep A))) z /
      monodromyFactor.{u,u} F E (tensorL (dualL (associatedArtinRep (swapRep T)))
        (associatedArtinRep (diagonalA A))) z := by
  apply inv_injective
  rw [← ratio_eq_inv ψ μ s A T z, MixedCross.ratio, inv_div,
    gamma_div ψ μ (conjRep s (swapRep T)) (diagonalA A) (swapRep A) rfl z,
    dual_tensor s T (diagonalA A) ht, dual_tensor s T (swapRep A) ht]

/-- The complement of `k`, in row order, indexes the factors of the transition. -/
private theorem normalizer_div_eq_row_product {d : Fin (m + 1) → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ}
    (hpar : ∀ j, HasParity (match s with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) (z : ℂ) :
    MixedSign.normalizer s ψ μ X k (diagonalA (X k)) z /
      MixedSign.normalizer s ψ μ X k (swapRep (X k)) z =
    ∏ i : Fin m, monodromyFactor.{u,u} F E
      (tensorL (dualL (associatedArtinRep (swapRep (X (k.succAbove i)))))
        (associatedArtinRep (swapRep (X k)))) z /
      monodromyFactor.{u,u} F E
        (tensorL (dualL (associatedArtinRep (swapRep (X (k.succAbove i)))))
          (associatedArtinRep (diagonalA (X k)))) z := by
  rw [MixedSign.normalizer_div_normalizer, MixedCross.transition, Fin.univ_succAbove m k,
    Finset.erase_cons, Finset.prod_map, Fin.coe_succAboveEmb]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact crossFactor_eq_div s ψ μ (X (k.succAbove i)) (X k) (hpar (k.succAbove i)) z

variable {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
  {ψW : AdditiveCharacter F E}
  {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
  {d : Fin m → ℕ} {Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- Transfer the row parameter through the intertwiner with the pinned pullback. -/
private theorem parameter_pullback (hc : letI := (fieldData F E).topology; Continuous σ)
    (B : ArthurRow.{u,t,l} σ hσ ψW c Y) :
    letI := (fieldData F E).topology
    letI := NormalizedIntertwining.isTopologicalRing (fieldData F E)
    HasParameter.{u,t,l} c Y
      (SmoothRep.pullback (glTwistContinuous σ _ hσ hc) B.rep) B.pos := by
  let := (fieldData F E).topology
  let := NormalizedIntertwining.isTopologicalRing (fieldData F E)
  obtain ⟨φ, hφ, R, hR, ⟨e⟩⟩ := B.parameter
  exact ⟨φ, hφ, R, hR, ⟨e.trans (twistEquiv.{u,l} σ hσ hc B.rep B.action B.twists).symm⟩⟩

/-- The automorphic object realizing the parameter supplies both hypotheses
for existence of Rankin–Selberg factors. -/
private theorem irreducible_admissible {P : MixedSign.Space.{u,max u l} F E (∑ j, d j)}
    {h : 0 < ∑ j, d j} (hp : HasParameter.{u,t,l} c Y P h) :
    letI := (fieldData F E).topology
    P.representation.IsIrreducible ∧ P.IsAdmissible := by
  let := (fieldData F E).topology
  obtain ⟨_, _, R, _, ⟨e⟩⟩ := hp
  exact ⟨SmoothRep.isIrreducible_of_equiv (A := R.obj) (B := P) e R.property.1,
    isAdmissible_of_equiv e R.property.2⟩

end MixedOperators

open MixedOperators

set_option maxHeartbeats 1600000 in
/-- The reversed pair has the varying block first. Its unique inversion
therefore compares the varying block against the dual of the fixed row. -/
private theorem mixedPairFactorRatioOfRow (hrow : RowFactorRatioStatement.{u,t,l}) :
    MixedPairFactorRatioStatement.{u,t,l} := by
  intro p _ F E lift _ ψ μ _ m d X k ε hpar _ _ _ σ hσ hc _ ψW _ ν c hfull
    hat low tgt₀ h₁ h₂ h L e hL
  let := (fieldData F E).topology
  let := NormalizedIntertwining.isTopologicalRing (fieldData F E)
  let K := E.asPadicField (p := p)
  let D := BlockShape.ofPair _ _ h₁ h₂ h
  let π := TwistedGL.thetaBlocks K (K := F.Carrier) σ hσ hc D
    (pairBlocks.{u,l} h₁ h₂ h hat.rep tgt₀.rep)
  have hP := parameter_pullback hc hat
  have hQ := parameter_pullback hc low
  have hQ' := parameter_pullback hc tgt₀
  have hπ : ∀ i : Fin 2, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible := by
    intro i
    fin_cases i
    · exact irreducible_admissible hQ'
    · exact irreducible_admissible hP
  obtain ⟨L', e', hL'⟩ := inversionPairFactorsExistence.{u,l} p K ψW ν _ D.reverse π hπ
    (Equiv.swap (0 : Fin 2) (1 : Fin 2))
  refine ⟨L', e', hL', ?_⟩
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈
      permutationInversions 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) := by
    rw [permutationInversions_swap]
    exact Finset.mem_singleton_self _
  have hh := hL ((0 : Fin 2), (1 : Fin 2)) hmem
  have hh' := hL' ((0 : Fin 2), (1 : Fin 2)) hmem
  have he := hrow ψW ν c hfull (fun j : Fin m => swapRep (X (k.succAbove j)))
    (diagonalA (X k)) (swapRep (X k)) rfl _ _ _ h₁ h₂ hP hQ hQ'
    (L 0 1) (L' (0 : Fin 2) (1 : Fin 2)) (e 0 1) (e' (0 : Fin 2) (1 : Fin 2))
    hh.1 hh.2 hh'.1 hh'.2
  filter_upwards [he] with z hz
  rw [normalizer_div_eq_row_product lift ψ μ X k hpar, ← hz]
  simp only [normalizingNumerator, normalizingDenominator, permutationInversions_swap,
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
    rowNormalizer, div_div_div_eq]
  rfl

/-- The quotient of the two Rankin–Selberg normalizers agrees near zero,
away from zero, with the quotient of the diagonal and swapped Arthur normalizers. -/
theorem mixedPairFactorRatio : MixedPairFactorRatioStatement.{u,t,l} :=
  mixedPairFactorRatioOfRow rowFactorRatio

end Langlands.Endoscopy.CoTempered
