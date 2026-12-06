import Langlands.Representation.Classification.TwistedProductOrdinaryDualProof
import Langlands.Representation.NormalizedIntertwining.RefinementInversions
import Langlands.Representation.NormalizedIntertwining.RefinementPairPolynomials
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-! # Normalizing factors under block refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory Classification GeneralLinear Geometric HarmonicAnalysis Polynomial RankinSelberg
open Plancherel UnramifiedOperatorFamily
open scoped BigOperators

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

section Polynomial

local notation "T" => F.canonicalTopologicalData

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
  (δ : ∀ i, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S i))
  (v : ∀ i, Fin (S i).length → ℝ)
  (σ : Equiv.Perm (Fin B.length))

local notation "D" => B.flatten S
local notation "δD" => Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ
local notation "τ" => refinedPermutation B S σ

variable (hπ : ∀ i : Fin B.length, letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
variable (hδ : ∀ (i : Fin B.length) (j : Fin (S i).length),
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible (δ i j).representation ∧ (δ i j).IsAdmissible)
variable (hiso : ∀ i : Fin B.length,
    Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced (S i) (δ i) (v i)))
variable (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
  (L' : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂ[X])
  (e' : Fin (B.flatten S).length → Fin (B.flatten S).length → ℂˣ × ℤ)
variable (hL : IsInversionPairFactors.{uF, uV} F ψ ν σ π L e)
  (hL' : IsInversionPairFactors.{uF, uV} F ψ ν (refinedPermutation B S σ)
    (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ) L' e')

include hπ hδ hiso hL hL'

set_option maxHeartbeats 1500000 in
private theorem eval_inversionPairPolynomial (ij : ↥(permutationInversions B.length σ))
    (z : ℂ) :
    (L ij.val.1 ij.val.2).eval (spectralPoint (T).residueCardinality z) =
      ∏ a : Fin (S ij.val.1).length, ∏ b : Fin (S ij.val.2).length,
        (L' (B.flattenBlockEquiv S ⟨ij.val.1, a⟩) (B.flattenBlockEquiv S ⟨ij.val.2, b⟩)).eval
          (spectralPoint (T).residueCardinality
            (z + (v ij.val.1 a : ℂ) - (v ij.val.2 b : ℂ))) := by
  let := (T).topology
  rcases ij with ⟨⟨i, j⟩, hij⟩
  let (k : Fin B.length) := (T).generalLinearTopologicalGroup (B.size k)
  let f := B.flattenBlockEquiv S
  obtain ⟨eᵢ⟩ := hiso i
  obtain ⟨eⱼ⟩ := hiso j
  obtain ⟨E⟩ := twistedProductOrdinaryDual.{uF, max uF uV} F T (B.size j) (B.positive j)
    (S j) (δ j) (v j) (fun b => (hδ j b).2)
  let eⱼv := (SmoothRep.contragredientIso eⱼ).symm ≪≫ SmoothRep.mkIso E
  let Q : Fin (S i).length → Fin (S j).length → ℂ[X] := fun a b => L' (f ⟨i, a⟩) (f ⟨j, b⟩)
  have hQ (a : Fin (S i).length) (b : Fin (S j).length) :
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ i a) (contragredientBlock (δ j) b) (Q a b) := by
    have hab := (hL' (f ⟨i, a⟩, f ⟨j, b⟩)
      ((mem_refinedPermutationInversions_iff B S σ ⟨i, a⟩ ⟨j, b⟩).mpr hij)).1
    let cert (ai bj : (k : Fin B.length) × Fin (S k).length) : Prop :=
      IsBlockPairLPolynomial.{uF, uV} F ψ ν (δ ai.1 ai.2)
        (contragredientBlock (δ bj.1) bj.2) (Q a b)
    have h := congrArg₂ cert (f.symm_apply_apply ⟨i, a⟩) (f.symm_apply_apply ⟨j, b⟩)
    exact h.mp hab
  simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using
    eval_blockPairLPolynomial_of_twistedProducts.{uF, uV} F ψ ν (S i) (S j)
      (π i) (contragredientBlock π j) (δ i) (contragredientBlock (δ j))
      (v i) (fun b => -v j b) (L i j) Q (hπ i).1
      (contragredientBlock_isIrreducible_isAdmissible F π j (hπ j)).1
      (fun a => (hδ i a).1)
      (fun b => (contragredientBlock_isIrreducible_isAdmissible F (δ j) b (hδ j b)).1)
      eᵢ eⱼv (hL (i, j) hij).1 hQ z

set_option maxHeartbeats 1200000 in
/-- The product of the polynomial denominators, at any fixed common shift,
agrees with the refined product at the repeated and shifted parameters. -/
theorem refinement_eval_inversionProduct (c : ℂ) (s : Fin B.length → ℂ) :
    ∏ ij ∈ permutationInversions B.length σ,
        (L ij.1 ij.2).eval (spectralPoint (T).residueCardinality (c + s ij.1 - s ij.2)) =
      ∏ kl ∈ permutationInversions (D).length τ,
        (L' kl.1 kl.2).eval (spectralPoint (T).residueCardinality
          (c + refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2)) := by
  let f := B.flattenBlockEquiv S
  let R (kl : Fin (D).length × Fin (D).length) : ℂ :=
    (L' kl.1 kl.2).eval (spectralPoint (T).residueCardinality
      (c + refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2))
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort (f := R),
    ← Fintype.prod_equiv (refinedInversionEquiv B S σ)
      (fun q => R (refinedInversionEquiv B S σ q).val) (fun kl => R kl.val) (fun _ => rfl),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [Fintype.prod_prod_type,
    eval_inversionPairPolynomial F ψ ν B S π δ v σ hπ hδ hiso L e L' e' hL hL' ij]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  change (L' (f ⟨ij.val.1, a⟩) (f ⟨ij.val.2, b⟩)).eval
      (spectralPoint (T).residueCardinality (c + s ij.val.1 - s ij.val.2 +
        (v ij.val.1 a : ℂ) - (v ij.val.2 b : ℂ))) =
    (L' (f ⟨ij.val.1, a⟩) (f ⟨ij.val.2, b⟩)).eval
      (spectralPoint (T).residueCardinality (c + refinedParameter B S v s (f ⟨ij.val.1, a⟩) -
        refinedParameter B S v s (f ⟨ij.val.2, b⟩)))
  have f_parameter (q : (i : Fin B.length) × Fin (S i).length) :
      refinedParameter B S v s (f q) = s q.1 + (v q.1 q.2 : ℂ) :=
    congrArg (fun q => s q.1 + (v q.1 q.2 : ℂ)) (f.symm_apply_apply q)
  rw [f_parameter, f_parameter]
  congr 2
  ring

end Polynomial

section Epsilon

variable {F} (T : F.TopologicalData) {m : ℕ}

private def uniformizerCoordinate (i : Fin m) : Fin m → F.Carrierˣ :=
  fun j => if j = i then T.uniformizerUnit else 1

private theorem parameterPoint_uniformizerCoordinate (s : Fin m → ℂ) (i : Fin m) :
    ((parameterPoint T s).val (uniformizerCoordinate T i) : ℂ) =
      spectralPoint T.residueCardinality (s i) := by
  let := T.topology
  change ((∏ j, T.unramifiedCharacter
    (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (s j))
    (uniformizerCoordinate T i j) : ℂˣ) : ℂ) = _
  rw [Finset.prod_eq_single i
    (fun j _ hj => by rw [uniformizerCoordinate, ite_eq_right hj, map_one]) (by simp)]
  rw [show uniformizerCoordinate T i i = T.uniformizerUnit by simp [uniformizerCoordinate],
    T.unramifiedCharacter_uniformizer,
    spectralPoint_eq_spectralParameter _ T.residueCardinality_real_pos]

private def pairEpsilonRegular (i j : Fin m) (e : ℂˣ × ℤ) : RegularFunction T (Fin m) :=
  letI := T.topology
  (e.1 : ℂ) • unramifiedEvaluationRegular (parameterNorms T (Fin m))
    ((uniformizerCoordinate T i * (uniformizerCoordinate T j)⁻¹) ^ e.2)

private theorem regularEval_pairEpsilonRegular (s : Fin m → ℂ) (i j : Fin m) (e : ℂˣ × ℤ) :
    regularEval T (pairEpsilonRegular T i j e) s =
      epsilonMonomial T.residueCardinality e.1 e.2 (s i - s j) := by
  let := T.topology
  change (e.1 : ℂ) * ((parameterPoint T s).val
    ((uniformizerCoordinate T i * (uniformizerCoordinate T j)⁻¹) ^ e.2) : ℂ) = _
  rw [map_zpow, map_mul, map_inv, Units.val_zpow_eq_zpow_val, Units.val_mul,
    Units.val_inv_eq_inv_val, parameterPoint_uniformizerCoordinate,
    parameterPoint_uniformizerCoordinate]
  have hq : (T.residueCardinality : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by exact_mod_cast T.residueCardinality_real_pos.ne')
  simp only [epsilonMonomial, spectralPoint]
  rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hq]
  congr 3
  ring

/-- The product of epsilon monomials as a regular function of the parameter
character. Each monomial is a scalar times evaluation at uniformizer powers. -/
def inversionEpsilonRegular (σ : Equiv.Perm (Fin m)) (e : Fin m → Fin m → ℂˣ × ℤ) :
    RegularFunction T (Fin m) :=
  ∏ ij ∈ permutationInversions m σ, pairEpsilonRegular T ij.1 ij.2 (e ij.1 ij.2)

theorem regularEval_inversionEpsilonRegular
    (σ : Equiv.Perm (Fin m)) (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) :
    regularEval T (inversionEpsilonRegular T σ e) s =
      ∏ ij ∈ permutationInversions m σ,
        epsilonMonomial T.residueCardinality (e ij.1 ij.2).1 (e ij.1 ij.2).2 (s ij.1 - s ij.2) := by
  let eval : RegularFunction T (Fin m) →* ℂ :=
    { toFun := fun b => regularEval T b s
      map_one' := rfl
      map_mul' _ _ := rfl }
  change eval (∏ ij ∈ permutationInversions m σ,
    pairEpsilonRegular T ij.1 ij.2 (e ij.1 ij.2)) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun ij _ => regularEval_pairEpsilonRegular T s _ _ _

theorem regularEval_inversionEpsilonRegular_ne_zero
    (σ : Equiv.Perm (Fin m)) (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) :
    regularEval T (inversionEpsilonRegular T σ e) s ≠ 0 := by
  rw [regularEval_inversionEpsilonRegular]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
    epsilonMonomial_ne_zero _ T.residueCardinality_real_pos _ _ _

/-- The normalizing denominator is its polynomial product times the
everywhere nonzero product of epsilon monomials. -/
theorem normalizingDenominator_eq_poly_mul_epsilon
    (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ)
    (s : Fin m → ℂ) :
    normalizingDenominator T σ L e s =
      (∏ ij ∈ permutationInversions m σ,
        (L ij.1 ij.2).eval (spectralPoint T.residueCardinality (s ij.1 - s ij.2))) *
        regularEval T (inversionEpsilonRegular T σ e) s := by
  rw [normalizingDenominator, Finset.prod_mul_distrib, regularEval_inversionEpsilonRegular]

end Epsilon

end Langlands.NormalizedIntertwining
