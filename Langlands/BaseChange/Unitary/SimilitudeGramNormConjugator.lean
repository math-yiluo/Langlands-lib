import Langlands.BaseChange.Unitary.SimilitudeTwistedGramWitness
import Langlands.Algebra.PushoutTensorNormSurjectivityProof

/-! # Norm conjugators over splitting algebras -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits)
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B R L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  {e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g} {σ : L ≃ₐ[k] L} {l : ℕ}
  {y : (s.baseChange (L ⊗[k] R)).similitudes}

local notation "F" => L ⊗[k] R
local notation "invAlg" => s.baseChange (F)
local notation "τ" => coefficientConjugate k L R σ
local notation "Tw" => coefficientUnits (B := B) τ
local notation "under" => (invAlg).underlyingUnit
local notation "mult" => (invAlg).multiplier
local notation "a" => extendUnit (F) (s.underlyingUnit g)
local notation "emb" => gramCentralizerMap (K := K) (R := F) e
local notation "act" => (show (invAlg).similitudes →* (invAlg).similitudes from s.pointsMap τ)
local notation "diag" => (show (invAlg).similitudes from s.diagonalPoints (F) g)

namespace TwistedGramWitness

variable (w : TwistedGramWitness (R := R) (K := K) e σ l y)

theorem norm_unit :
    w.conjugator * under (similitudeOrderedNorm act l y) = a * w.conjugator := by
  rw [similitudeOrderedNorm_map (under) (T := act) (S := Tw) (fun _ => rfl)]
  exact w.norm_eq

/-- The torus element may be transported by any similitude conjugating
 the ordered norm, since the ratio of two conjugators centralizes `g`. -/
theorem transport_iff (c : (invAlg).similitudes)
    (hc : c⁻¹ * (diag) * c = similitudeOrderedNorm act l y)
    (x : ((F) ⊗[k] B)ˣ) (p : (CentralizerAlgebra k K P (F))ˣ) :
    x = (under c)⁻¹ * emb p * under c ↔ w.conjugator * x * w.conjugator⁻¹ = emb p := by
  have hu := congrArg (under) hc
  rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at hu
  change a * under c = under c * _ at hu
  have hcomm : Commute (w.conjugator * (under c)⁻¹) (a) := by
    change w.conjugator * (under c)⁻¹ * a = a * (w.conjugator * (under c)⁻¹)
    rw [← mul_left_inj (under c), mul_assoc, hu,
      ← mul_assoc, inv_mul_cancel_right, w.norm_unit, mul_assoc, inv_mul_cancel_right]
  obtain ⟨v, hv⟩ := exists_gramCentralizerMap_of_commute (K := K) e _ hcomm
  have H := (Commute.all v p).map (emb)
  rw [hv] at H
  have he : w.conjugator * ((under c)⁻¹ * emb p * under c) = emb p * w.conjugator := by
    rw [← mul_assoc, ← mul_assoc, H.eq, mul_assoc, inv_mul_cancel_right]
  rw [← mul_right_inj w.conjugator, he]
  exact (mul_inv_eq_iff_eq_mul).symm

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]

include w in
theorem exists_normConjugator
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)
    (hs : Function.Surjective (tensorNormUnits K P (FixedAlgebra k K (F)))) :
    ∃ c : (invAlg).similitudes,
      c⁻¹ * (diag) * c = similitudeOrderedNorm act l y := by
  obtain ⟨p, hp⟩ := hs w.parameter
  let u := (gramCentralizerUnits (K := K) (R := F) e p).val
  have hu : (invAlg).leftGram u = (invAlg).leftGram w.conjugator := by
    rw [w.gram_eq, ← hp]
    exact gramCentralizerUnits_gram e hn p
  have hc : Commute u (a) := Subgroup.mem_centralizer_singleton_iff.mp
    (gramCentralizerUnits (K := K) (R := F) e p).property
  let t := u⁻¹ * w.conjugator
  have ht : (invAlg).leftGram t = AlgebraInvolution.scalarUnits (1 : (F)ˣ) := by
    rw [map_one, ← mul_right_inj u, ← mul_left_inj ((invAlg).units u), mul_one,
      ← AlgebraInvolution.leftGram_mul, show u * t = w.conjugator from mul_inv_cancel_left _ _]
    exact hu.symm
  let c : (invAlg).similitudes := ⟨(t, 1), ((invAlg).mem_similitudes_iff_units _).mpr ht⟩
  refine ⟨c, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (under) (c⁻¹ * (diag) * c) = under (similitudeOrderedNorm act l y)
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    change a * (u⁻¹ * w.conjugator) = u⁻¹ * w.conjugator * _
    rw [← mul_assoc, hc.inv_left.symm.eq, mul_assoc, mul_assoc, ← w.norm_unit]
  · change (mult) (c⁻¹ * (diag) * c) = mult (similitudeOrderedNorm act l y)
    rw [map_mul, map_mul, map_inv, mul_comm (mult c)⁻¹, inv_mul_cancel_right,
      similitudeOrderedNorm_map (mult) (T := act) (S := Units.map (τ).toMonoidHom) (fun _ => rfl),
      w.multiplier_eq]

end TwistedGramWitness

/-- A map from an algebraically closed coefficient field suffices to split
 the quadratic extension in the centralizer over a test algebra. -/
theorem tensorNormUnits_surjective_of_algClosed {M E : Type} [Field M] [Field E]
    [Algebra k M] [Algebra M P] [IsScalarTower k M P] [Algebra.IsPushout k M K P]
    [FiniteDimensional k M] [Algebra.IsSeparable k M] [FiniteDimensional K P]
    [Algebra k E] [IsAlgClosed E] (f : E →ₐ[k] R) :
    Function.Surjective (tensorNormUnits K P (FixedAlgebra k K R)) := by
  let i : E →ₐ[k] FixedAlgebra k K R := Algebra.TensorProduct.includeRight.comp f
  let : Algebra E (FixedAlgebra k K R) := i.toRingHom.toAlgebra
  let : IsScalarTower k E (FixedAlgebra k K R) := IsScalarTower.of_algebraMap_eq fun t =>
    (i.commutes t).symm
  exact Langlands.Algebra.pushoutTensorNormSurjective k K M P E (FixedAlgebra k K R)
    (fun _ => IsAlgClosed.splits _) ⟨IsAlgClosed.lift⟩

end Langlands.BaseChange.Unitary.SimilitudeTorus
