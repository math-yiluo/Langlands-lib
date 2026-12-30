import Langlands.Endoscopy.Rigid.Global.ThetaDivisor

/-! # Evaluation on the finite band from a lifted divisor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta

open Galois Multiplicative Numerator
open scoped Classical

universe u v

/-- Signed exponents modulo the level. -/
def frac (n : ℕ+) : ℤ →+ AddCircle (1 : ℚ) where
  toFun k := ↑((k : ℚ) / (n : ℕ))
  map_zero' := by simp
  map_add' _ _ := by rw [Int.cast_add, add_div, AddCircle.coe_add]

theorem frac_zero_iff (n : ℕ+) (k : ℤ) : frac n k = 0 ↔ ((n : ℕ) : ℤ) ∣ k := by
  have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  change (↑((k : ℚ) / (n : ℕ)) : AddCircle (1 : ℚ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    rw [zsmul_eq_mul, mul_one, eq_div_iff hn, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz.symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [zsmul_eq_mul, mul_one, eq_div_iff hn, mul_comm]; push_cast; rfl⟩

theorem frac_torsion (n : ℕ+) (k : ℤ) : (n : ℕ) • frac n k = 0 := by
  rw [← map_nsmul, frac_zero_iff]
  simp

theorem pow_num_frac {C : Type*} [Group C] {n : ℕ+} {z : C} (hz : z ^ (n : ℕ) = 1)
    (k : ℤ) : z ^ num n (frac n k) = z ^ k := by
  have h : frac n ((num n (frac n k) : ℤ) - k) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa [fraction, frac] using fraction_num (frac_torsion n k)
  obtain ⟨t, ht⟩ := (frac_zero_iff _ _).mp h
  rw [← zpow_natCast, ← div_eq_one, div_eq_mul_inv, ← zpow_sub, ht, zpow_mul,
    zpow_natCast, hz, one_zpow]

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {i : Index F}
  {A : Type v} [CommGroup A] {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]
  {R : Presentation i.level.Quot (AlgebraicClosure F) A i.level.order.val X}
  {d : X →+ (i.PlacesAbove ι → ℤ)}

local notation "Q" => i.level.Quot
local notation "W" => i.PlacesAbove ι
local notation "N" => i.level.order.val
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

namespace DivisorLift
variable (P : DivisorLift R d)

private theorem sum_place (q : Q) (v : ↥i.places) (f : Q → ↥i.places → ℤ) :
    (∑ r : Q, ∑ u : ↥i.places,
      if i.placeAt ι r u = i.placeAt ι q v then f r u else 0) =
    ∑ τ : (i.atPlace ι v.val).Quot, f (q * i.incl ι v.val τ) v := by
  have h (r : Q) : (∑ u : ↥i.places,
      if i.placeAt ι r u = i.placeAt ι q v then f r u else 0) =
      if i.placeAt ι r v = i.placeAt ι q v then f r v else 0 := by
    apply Finset.sum_eq_single_of_mem v (Finset.mem_univ v)
    intro u _ huv
    exact ite_eq_right fun he => huv (congrArg Sigma.fst he)
  simp_rw [h]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun τ _ => q * i.incl ι v.val τ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Index.placeAt_mul_incl q v τ⟩
  · exact fun _ _ _ _ he => i.incl_injective ι _ (mul_left_cancel he)
  · intro r hr
    have he := (Finset.mem_filter.mp hr).2.symm
    have hq : q • i.liftPlace ι v.val = r • i.liftPlace ι v.val :=
      eq_of_heq (Sigma.mk.inj he).2
    have hm : q⁻¹ * r ∈ (i.incl ι v.val).range := by
      rw [← Index.stabilizer_liftPlace, MulAction.mem_stabilizer_iff, mul_smul,
        ← hq, inv_smul_smul]
    obtain ⟨τ, hτ⟩ := hm
    exact ⟨τ, Finset.mem_univ _, by rw [hτ, mul_inv_cancel_left]⟩

theorem sum_coset (x : X) (q : Q) (v : ↥i.places) :
    ∑ τ : (i.atPlace ι v.val).Quot, P.weight ((q * i.incl ι v.val τ)⁻¹ • x) v =
      N * d x (i.placeAt ι q v) := by
  rw [← P.norm_at]
  exact (sum_place q v (fun r => P.weight (r⁻¹ • x))).symm

/-- The negative of the weight divided by the level, translated in each column. -/
private def characterValue (x : X) : M ι i :=
  ⟨fun v q => if hv : v ∈ i.places then
      frac i.level.order (-P.weight (q⁻¹ • x) ⟨v, hv⟩) else 0, by
    refine ⟨fun v hv q => dite_eq_right hv, fun v q => ?_, fun v q => ?_, fun q => ?_⟩
    · by_cases hv : v ∈ i.places
      · simp only [dite_eq_left hv, frac_torsion]
      · simp [hv]
    · by_cases hv : v ∈ i.places
      · simp only [dite_eq_left hv, ← map_sum, Finset.sum_neg_distrib, frac_zero_iff]
        rw [P.sum_coset x q ⟨v, hv⟩]
        simp
      · simp [hv]
    · rw [← Finset.sum_attach]
      simp only [Finset.attach_eq_univ, dite_eq_left (Subtype.property _), ← map_sum,
        Finset.sum_neg_distrib, P.degree, neg_zero, map_zero]⟩

private theorem value_at (x : X) (v : Place F) (hv : v ∈ i.places) (q : Q) :
    (P.characterValue x).val v q = frac i.level.order (-P.weight (q⁻¹ • x) ⟨v, hv⟩) :=
  dite_eq_left hv

/-- The homomorphism into the finite character module. -/
def character : X →+ M ι i where
  toFun := P.characterValue
  map_zero' := by
    ext v q
    change (P.characterValue 0).val v q = 0
    by_cases hv : v ∈ i.places
    · rw [P.value_at _ v hv, smul_zero, map_zero, Pi.zero_apply, neg_zero, map_zero]
    · exact (P.characterValue 0).property.1 v hv q
  map_add' x y := by
    ext v q
    change (P.characterValue (x + y)).val v q =
      (P.characterValue x).val v q + (P.characterValue y).val v q
    by_cases hv : v ∈ i.places
    · rw [P.value_at _ v hv, P.value_at _ v hv, P.value_at _ v hv, smul_add, map_add,
        Pi.add_apply, neg_add, map_add]
    · rw [(P.characterValue _).property.1 v hv, (P.characterValue _).property.1 v hv,
        (P.characterValue _).property.1 v hv, add_zero]

theorem character_at (x : X) (v : ↥i.places) (q : Q) :
    (P.character x).val v.val q = frac i.level.order (-P.weight (q⁻¹ • x) v) := by
  exact P.value_at x v.val v.property q

theorem character_β (q : Q) (j : Col A) : P.character (R.β q j) = 0 := by
  ext v r
  by_cases hv : v ∈ i.places
  · rw [P.character_at _ ⟨v, hv⟩ r, R.smul_β]
    exact (frac_zero_iff _ _).mpr (dvd_neg.mpr (P.divisible _ _ _))
  · exact (P.character _).property.1 v hv r

theorem character_smul (σ : Γ) (x : X) :
    P.character (i.quotient σ • x) = σ • P.character x := by
  ext v q
  rw [M.smul_val]
  change _ = (P.character x).val v (i.quotient σ⁻¹ * q)
  by_cases hv : v ∈ i.places
  · rw [P.character_at _ ⟨v, hv⟩, P.character_at _ ⟨v, hv⟩]
    simp [mul_smul]
  · rw [(P.character _).property.1 v hv, (P.character _).property.1 v hv]

/-- Evaluation of a band point after pullback to the lattice. -/
def functional (p : LevelPoints ι i K) : Multiplicative X →* Kˣ where
  toFun x := p.eval (P.character x.toAdd)
  map_one' := by simp [LevelPoints.eval_zero]
  map_mul' x y := by simp [LevelPoints.eval_add]

variable [Finite A]

private theorem desc (p : LevelPoints ι i K) :
    ∃ a : A, ∀ x : X, R.char (ofAdd x) a = p.eval (P.character x) := by
  apply R.descends (P.functional p)
  intro q j
  change p.eval (P.character (R.β q j)) = 1
  rw [P.character_β, LevelPoints.eval_zero]

/-- The finite band homomorphism obtained by character duality. -/
def evaluate : LevelPoints ι i K →* A where
  toFun p := (P.desc p).choose
  map_one' := R.separates fun x => by rw [(P.desc 1).choose_spec, LevelPoints.one_eval, map_one]
  map_mul' p t := R.separates fun x => by
    rw [(P.desc (p * t)).choose_spec, LevelPoints.mul_eval, map_mul,
      (P.desc p).choose_spec, (P.desc t).choose_spec]

theorem char_evaluate (p : LevelPoints ι i K) (x : X) :
    R.char (ofAdd x) (P.evaluate p) = p.eval (P.character x) := (P.desc p).choose_spec x

theorem evaluate_smul [MulDistribMulAction Gal(AlgebraicClosure F/F) A]
    (hc : ∀ (σ : Γ) (x : X) (a : A),
      R.char (ofAdd (i.quotient σ • x)) (σ • a) = σ • R.char (ofAdd x) a)
    (σ : Γ) (p : LevelPoints ι i K) : P.evaluate (σ • p) = σ • P.evaluate p := by
  apply R.separates
  intro x
  obtain ⟨y, rfl⟩ := MulAction.surjective (i.quotient σ) x
  rw [P.char_evaluate, P.character_smul, LevelPoints.smul_eval, inv_smul_smul,
    hc, P.char_evaluate]

theorem char_identityMap (b : W) (q : Q) (z : i.RootRatios ι) (x : X) :
    R.char (ofAdd x) (P.evaluate (Index.identityMap b q z)) =
      (∏ v : ↥i.places, z.val.val (i.placeAt ι q v) b ^ P.weight (q⁻¹ • x) v)⁻¹ := by
  rw [P.char_evaluate, Index.identityMap_eval, Index.identityValue, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [P.character_at, pow_num_frac (z.pow _ _), zpow_neg]

end DivisorLift
end Langlands.Endoscopy.Rigid.Global.Theta
