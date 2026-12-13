import Langlands.BaseChange.Unitary.SimilitudeTwistedGramNorm

/-! # The centralizer unit and Gram of a twisted point -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits)
open Langlands.TraceFormula
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B R L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g) (σ : L ≃ₐ[k] L) (l : ℕ)

local notation "F" => L ⊗[k] R
local notation "invAlg" => s.baseChange (F)
local notation "τ" => coefficientConjugate k L R σ
local notation "Tw" => coefficientUnits (B := B) τ
local notation "A" => (F) ⊗[k] B
local notation "under" => (invAlg).underlyingUnit
local notation "mult" => (invAlg).multiplier
local notation "a" => extendUnit (F) (s.underlyingUnit g)
local notation "emb" => gramCentralizerMap (K := K) (R := F) e
local notation "fixEmb" => gramFixedUnits (K := K) (R := F) e
local notation "act" => (show (invAlg).similitudes →* (invAlg).similitudes from s.pointsMap τ)

/-- An algebra conjugator of the ordered norm, the induced twisted
centralizer coordinate, and the fixed-algebra parameter of its left Gram. -/
structure TwistedGramWitness (y : (invAlg).similitudes) where
  conjugator : (A)ˣ
  norm_eq : conjugator * similitudeOrderedNorm Tw l (under y) = a * conjugator
  multiplier_eq : similitudeOrderedNorm (Units.map (τ).toMonoidHom) l (mult y) =
    (invAlg).multiplier (s.diagonalPoints (F) g)
  central : (CentralizerAlgebra k K P (F))ˣ
  point_eq : conjugator * under y = emb central * Tw conjugator
  parameter : (FixedAlgebra k K (F))ˣ
  gram_eq : (invAlg).leftGram conjugator = fixEmb parameter

variable {σ l}
variable {y z : (s.baseChange (L ⊗[k] R)).similitudes}

private theorem twistedNorm_central (h : IsCyclicAlgebra σ l) (W : (A)ˣ)
    (hw : W * similitudeOrderedNorm Tw l (under y) = a * W) :
    ∃ b : (CentralizerAlgebra k K P (F))ˣ, W * under y = emb b * Tw W := by
  let n := similitudeOrderedNorm Tw l (under y)
  have ht : Tw a = a := by
    apply Units.ext
    change (τ) 1 ⊗ₜ[k] (s.underlyingUnit g).val = (1 : F) ⊗ₜ[k] (s.underlyingUnit g).val
    rw [map_one]
  have hn : Tw W * Tw n = a * Tw W := by rw [← map_mul, show W * n = _ from hw, map_mul, ht]
  have hy : (under y)⁻¹ * n * under y = Tw n := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact (similitudeOrderedNorm_rotate (coefficientUnits_iterate h (under y))).symm
  obtain ⟨b, hb⟩ := exists_gramCentralizerMap_of_commute (K := K) e _
    (commute_of_norm_conjugator hw hn hy)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

variable [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P]
  (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val)

include hn in
set_option maxHeartbeats 600000 in
theorem exists_twistedGramWitness [CharZero k] (h : IsCyclicAlgebra σ l) (W : (A)ˣ)
    (hw : W⁻¹ * a * W = under (similitudeOrderedNorm act l y))
    (hm : mult (similitudeOrderedNorm act l y) = mult (s.diagonalPoints (F) g)) :
    Nonempty (TwistedGramWitness (R := R) (K := K) e σ l y) := by
  obtain ⟨hc, -⟩ := exists_gram_conjugate (invAlg) (g := s.diagonalPoints (F) g)
    (g' := similitudeOrderedNorm act l y) hw hm
  obtain ⟨d, hd⟩ := exists_gramFixedParameter e hn W hc
  have hw := hw.trans (similitudeOrderedNorm_map (under) (T := act) (S := Tw) (fun _ => rfl) l y)
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hw
  have hm := (similitudeOrderedNorm_map (mult) (T := act)
    (S := Units.map (τ).toMonoidHom) (fun _ => rfl) l y).symm.trans hm
  obtain ⟨b, hb⟩ := twistedNorm_central (K := K) e (y := y) h W hw.symm
  exact ⟨⟨W, hw.symm, hm, b, hb, d, hd.symm⟩⟩

namespace TwistedGramWitness

variable {e}

/-- Pair the centralizer unit with the multiplier of the point. -/
def ambient (w : TwistedGramWitness (R := R) (K := K) e σ l y) : Ambient k K P (F) :=
  (w.central, mult y)

variable [FiniteDimensional K P]

include hn in
set_option maxHeartbeats 600000 in
theorem resolution_eq (w : TwistedGramWitness (R := R) (K := K) e σ l y) :
    resolution k K P (F) w.ambient = w.parameter / fixedUnitMap K τ w.parameter := by
  have he : (invAlg).leftGram (Tw w.conjugator) = fixEmb (fixedUnitMap K τ w.parameter) := by
    rw [← coefficientUnits_leftGram, w.gram_eq]
    exact gramFixedUnits_naturality e τ _
  have hN (p : (CentralizerAlgebra k K P (F))ˣ) :
      (invAlg).leftGram (emb p) = fixEmb (tensorNormUnits K P (FixedAlgebra k K (F)) p) := by
    have H := gramCentralizerUnits_gram e hn p
    rw [gramCentralizerUnits_val] at H
    exact H
  exact (twisted_gram_scalar_iff (E := emb) (I := fixEmb)
    (j := scalarUnits (k := k) (K := K) (R := F)) (N := tensorNormUnits K P (FixedAlgebra k K (F)))
    (c := mult y) (gramFixedUnits_injective (K := K) (R := F) e)
    (gramFixedUnits_scalar (K := K) (R := F) e) hN (gramCentralizerMap_commute (K := K) (R := F) e) w.gram_eq he w.point_eq).mp
    (((invAlg).mem_similitudes_iff_units _).mp y.property)

omit [Algebra.IsQuadraticExtension K P] [Algebra.IsSeparable K P] [FiniteDimensional K P] in
private theorem central_change (h : IsCyclicAlgebra σ l)
    (w : TwistedGramWitness (R := R) (K := K) e σ l y)
    (v : TwistedGramWitness (R := R) (K := K) e σ l z)
    (r : (invAlg).similitudes) (hr : r⁻¹ * y * act r = z) :
    ∃ p, emb p = w.conjugator * under r * v.conjugator⁻¹ := by
  apply exists_gramCentralizerMap_of_commute (K := K) e
  apply commute_of_norm_conjugator w.norm_eq v.norm_eq
  have hi := congrArg (under) hr
  rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul] at hi
  have H := similitudeOrderedNorm_intertwine (T := Tw) (w := under r)
    (x := under y) (y := under z) l hi.symm
  rw [coefficientUnits_iterate h] at H
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, H]

include hn in
set_option maxHeartbeats 900000 in
theorem exists_conjugator_iff (h : IsCyclicAlgebra σ l)
    (w : TwistedGramWitness (R := R) (K := K) e σ l y)
    (v : TwistedGramWitness (R := R) (K := K) e σ l z)
    (Q : (A)ˣ → (F)ˣ → Prop) :
    (∃ r, r⁻¹ * y * act r = z ∧ Q (w.conjugator * under r * v.conjugator⁻¹) (mult r)) ↔
    (∃ p : Ambient k K P (F), p / ambientMap τ p = w.ambient / v.ambient ∧
      resolution k K P (F) p = w.parameter / v.parameter ∧ Q (emb p.1) p.2) := by
  refine twisted_gram_equivalent_iff (under) (mult) (t := invAlg) (θ := act)
    (T := Tw) (S := Units.map (τ).toMonoidHom)
    (s := Units.map (centralizerMap K P τ).toMonoidHom) (E := emb) (I := fixEmb)
    (j := scalarUnits (k := k) (K := K) (R := F)) (N := tensorNormUnits K P (FixedAlgebra k K (F)))
    (q := resolution k K P (F)) (y := y) (z := z)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ h₁ h₂ => Subtype.ext (Prod.ext h₁ h₂))
    (fun r => ((invAlg).mem_similitudes_iff_units _).mp r.property)
    (fun b c hb => ⟨⟨(b,c), ((invAlg).mem_similitudes_iff_units _).mpr hb⟩, rfl, rfl⟩)
    (gramCentralizerMap_injective (K := K) (R := F) e) (gramCentralizerMap_naturality e τ)
    (gramFixedUnits_injective (K := K) (R := F) e) (gramFixedUnits_scalar (K := K) (R := F) e)
    ?_ (gramCentralizerMap_commute (K := K) (R := F) e) (fun _ _ => rfl)
    w.point_eq v.point_eq w.gram_eq v.gram_eq (central_change h w v) Q
  intro p
  have H := gramCentralizerUnits_gram e hn p
  rw [gramCentralizerUnits_val] at H
  exact H

include hn in
theorem isTwistedConjugate_iff (h : IsCyclicAlgebra σ l)
    (w : TwistedGramWitness (R := R) (K := K) e σ l y)
    (v : TwistedGramWitness (R := R) (K := K) e σ l z) :
    IsTwistedConjugate ⊤ act y z ↔
      CyclicResolutionEquivalent (ambientMap τ) (resolution k K P (F))
        w.ambient w.parameter v.ambient v.parameter := by
  simpa only [IsTwistedConjugate, Subgroup.mem_top, true_and, and_true, CyclicResolutionEquivalent]
    using exists_conjugator_iff hn h w v (fun _ _ => True)

end TwistedGramWitness

end Langlands.BaseChange.Unitary.SimilitudeTorus
