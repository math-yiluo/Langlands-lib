import Langlands.Endoscopy.Rigid.Global.ThetaEvaluation

/-! # The finite cup on a lifted divisor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta.DivisorLift

open Galois Multiplicative
open scoped Classical

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}
  {A : Type v} [CommGroup A] {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]
  {R : Presentation i.level.Quot (AlgebraicClosure F) A i.level.order.val X}
  {d : X →+ (i.PlacesAbove ι → ℤ)} (P : DivisorLift R d)

local notation "Q" => i.level.Quot
local notation "W" => i.PlacesAbove ι
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Pair a translated weight with a ratio, without a torsion restriction. -/
def pair (b : W) (q : Q) (x : X) : i.PlaceRatios ι →* Kˣ where
  toFun z := ∏ v : ↥i.places, z.val (i.placeAt ι q v) b ^ P.weight (q⁻¹ • x) v
  map_one' := by simp
  map_mul' z t := by simp [mul_zpow, Finset.prod_mul_distrib]

theorem pair_apply (b : W) (q : Q) (x : X) (z : i.PlaceRatios ι) :
    P.pair b q x z = ∏ v : ↥i.places, z.val (i.placeAt ι q v) b ^ P.weight (q⁻¹ • x) v := rfl

theorem pair_change (b c : W) (q : Q) (x : X) (z : i.PlaceRatios ι) :
    P.pair b q x z = P.pair c q x z := by
  have h : (∏ v : ↥i.places, z.val b c ^ P.weight (q⁻¹ • x) v) = 1 := by
    let m : Multiplicative ℤ →* Kˣ := {
      toFun t := z.val b c ^ t.toAdd
      map_one' := zpow_zero _
      map_mul' a e := zpow_add _ a.toAdd e.toAdd }
    change (∏ v : ↥i.places, m (ofAdd (P.weight (q⁻¹ • x) v))) = 1
    rw [← map_prod, ← ofAdd_sum, P.degree, ofAdd_zero, map_one]
  refine Eq.trans (mul_one _).symm ?_
  rw [← h]
  simp only [pair_apply, ← Finset.prod_mul_distrib,
    ← mul_zpow, Index.PlaceRatios.ratio]

theorem pair_smul (b : W) (σ : Γ) (q : Q) (x : X) (z : i.PlaceRatios ι) :
    P.pair b (i.quotient σ * q) x (σ • z) =
      σ • P.pair b q ((i.quotient σ)⁻¹ • x) z := by
  rw [P.pair_change b (i.shift ι (i.quotient σ)⁻¹ b) q]
  simp only [pair_apply, Index.PlaceRatios.smul_val,
    Index.shift_placeAt, inv_mul_cancel_left, mul_inv_rev, mul_smul, Finset.smul_prod', smul_zpow']

/-- The cochain contracting the chosen roots with translates of the integral weight. -/
def correction (b : W) (a : i.RatioCocycle ι) (q : Q) : Multiplicative X →* Kˣ where
  toFun x := ∏ r : Q, P.pair b (q * r) x.toAdd (a.lift.root q r)
  map_one' := by simp [pair]
  map_mul' x y := by simp [pair, smul_add, zpow_add, Finset.prod_mul_distrib]

theorem correction_apply (b : W) (a : i.RatioCocycle ι) (q : Q) (x : X) :
    P.correction b a q (ofAdd x) = ∏ r : Q, P.pair b (q * r) x (a.lift.root q r) := rfl

private theorem constant_prod (b : W) (a : i.RatioCocycle ι) (s t : Q) (x : X) :
    (∏ r : Q, P.pair b (s * t * r) x (a.lift.root s t)) =
      ∏ w : W, (a.a s t).val w b ^ d x w := by
  refine (Equiv.prod_comp (Equiv.mulLeft (s * t)) (fun q => P.pair b q x (a.lift.root s t))).trans ?_
  refine (P.prod_norm x (fun w => (a.lift.root s t).val w b)).trans ?_
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro w _
  rw [← a.lift_pow]
  change ((a.lift.root s t).val w b ^ d x w) ^ i.level.order.val =
    ((a.lift.root s t).val w b ^ i.level.order.val) ^ d x w
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

private theorem delta_prod (b : W) (a : i.RatioCocycle ι) (σ : Γ) (t : Q) (x : X) :
    (∏ r : Q, P.pair b (i.quotient σ * t * r) x (a.lift.delta σ t r).val) =
      (σ • P.correction b a t (ofAdd ((i.quotient σ)⁻¹ • x)) *
        P.correction b a (i.quotient σ) (ofAdd x)) /
      (P.correction b a (i.quotient σ * t) (ofAdd x) *
        ∏ w : W, (a.a (i.quotient σ) t).val w b ^ d x w) := by
  have hs (r : Q) :
      P.pair b (i.quotient σ * t * r) x (σ • a.lift.root t r) =
      σ • P.pair b (t * r) ((i.quotient σ)⁻¹ • x) (a.lift.root t r) := by
    rw [mul_assoc, P.pair_smul]
  have ht : (∏ r : Q, P.pair b (i.quotient σ * t * r) x (a.lift.root (i.quotient σ) (t * r))) =
      P.correction b a (i.quotient σ) (ofAdd x) := by
    rw [P.correction_apply]
    apply Fintype.prod_equiv (Equiv.mulLeft t)
    intro r
    rw [mul_assoc]
    rfl
  simp only [KummerLift.delta, map_div, map_mul, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, hs, ht, P.constant_prod, ← Finset.smul_prod']
  rfl

/-- Evaluating the finite cup recovers the divisor product up to the differential
of the cochain of roots. -/
theorem char_finiteCup [Finite A] (b : W) (a : i.RatioCocycle ι) (σ τ : Γ) (x : X) :
    R.char (ofAdd x) (P.evaluate ((a.lift.finiteCup b).val (σ, τ))) *
      (P.correction b a (i.quotient σ) (ofAdd x) *
        (σ • P.correction b a (i.quotient τ) (ofAdd ((i.quotient σ)⁻¹ • x)))) =
      P.correction b a (i.quotient (σ * τ)) (ofAdd x) *
        ∏ w : W, (a.a (i.quotient σ) (i.quotient τ)).val w b ^ d x w := by
  have e : (a.lift.finiteCup b).val (σ, τ) =
      ∏ r : Q, Index.identityMap b (i.quotient σ * i.quotient τ * r)
        (a.lift.delta σ (i.quotient τ) r) := rfl
  have he (q : Q) (z : i.RootRatios ι) :
      R.char (ofAdd x) (P.evaluate (Index.identityMap b q z)) =
        (P.pair b q x z.val)⁻¹ := P.char_identityMap b q z x
  rw [e, map_prod, map_prod, map_mul i.quotient]
  simp_rw [he]
  rw [Finset.prod_inv_distrib, P.delta_prod, inv_div, mul_comm (P.correction b a (i.quotient σ) _),
    div_mul_cancel]

end Langlands.Endoscopy.Rigid.Global.Theta.DivisorLift
