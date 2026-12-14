import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateOrbit
import Langlands.LocalField.Normalization.Proof
import Langlands.LocalField.RingHomContinuity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Comparison of cyclic orbits by lifting residue generators -/

set_option autoImplicit false
open scoped Padic
open Polynomial IsLocalRing
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal

private theorem liftRoot {R : Type} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    {n : ℕ} (hn : (n : ResidueField R) ≠ 0) (z : (ResidueField R)ˣ)
    (hz : IsPrimitiveRoot z n) : ∃ a : R, IsPrimitiveRoot a n := by
  have hn' : n ≠ 0 := by intro e; simp [e] at hn
  have hz' : IsPrimitiveRoot (z : ResidueField R) n := IsPrimitiveRoot.coe_units_iff.mpr hz
  obtain ⟨b, hb⟩ := residue_surjective (z : ResidueField R)
  have heval : (X ^ n - C (1 : R)).eval b ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [eval_sub, eval_pow, eval_X, eval_one, map_sub, map_pow, map_one, hb, hz'.pow_eq_one,
      sub_self]
  have hder : IsUnit ((X ^ n - C (1 : R)).derivative.eval b) := by
    rw [← residue_ne_zero_iff_isUnit]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_natCast,
      eval_pow, eval_X, map_mul, map_natCast, map_pow, hb]
    exact mul_ne_zero hn (pow_ne_zero _ z.ne_zero)
  obtain ⟨a, ha, hab⟩ := HenselianRing.is_henselian _ (monic_X_pow_sub_C _ hn') b heval (hder.map _)
  rw [← residue_eq_zero_iff, map_sub, hb, sub_eq_zero] at hab
  refine ⟨a, ?_, fun l hl => hz'.dvd_of_pow_eq_one l ?_⟩
  · simpa [Polynomial.IsRoot, sub_eq_zero] using ha
  · rw [← hab, ← map_pow, hl, map_one]

private theorem unramifiedRoot {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r) :
    ∃ a : U.field.Carrier, IsPrimitiveRoot a (p ^ r - 1) := by
  let T := U.localData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := IsTopologicalAddGroup.rightUniformSpace U.field.Carrier
  have := isUniformAddGroup_of_addCommGroup (G := U.field.Carrier)
  let := T.finite_residueField
  let := T.residueCharP
  have hr : T.residueDegree = r := by
    have h := T.ramificationIndex_mul_residueDegree
    rw [show T.ramificationIndex = 1 from U.unramified, one_mul] at h
    exact h.trans U.cyclic.2.1
  have hc : Nat.card T.ResidueField = p ^ r := T.residueCardinality_eq_pow.trans (by rw [hr])
  obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := T.ResidueFieldˣ)
  rw [Nat.card_units, hc] at hz
  have hn : ((p ^ r - 1 : ℕ) : T.ResidueField) ≠ 0 := by
    rw [Nat.cast_sub (one_le_pow₀ (Fact.out : p.Prime).one_le), Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow U.cyclic.pos.ne', Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  let : HenselianRing T.Integers (maximalIdeal T.Integers) := inferInstanceAs
    (HenselianRing (ValuativeRel.valuation U.field.Carrier).integer (maximalIdeal _))
  obtain ⟨a, ha⟩ := liftRoot (R := T.Integers) hn z (IsPrimitiveRoot.iff_orderOf.mpr hz)
  exact ⟨a, ha.map_of_injective (f := T.Integers.subtype) Subtype.val_injective⟩

open Langlands.DieudonneModule

private theorem wittRoot (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 0 < r)
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k] :
    ∃ z : FractionRing (WittVector p k), IsPrimitiveRoot z (p ^ r - 1) ∧
      WittVector.FractionRing.frobenius p k z = z ^ p := by
  have : NeZero ((p ^ r - 1 : ℕ) : k) := by
    constructor
    rw [Nat.cast_sub (one_le_pow₀ (Fact.out : p.Prime).one_le), Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow hr.ne', Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (p ^ r - 1)
  let W := WittVector p k
  let K := FractionRing W
  have hi : Function.Injective (WittVector.teichmuller p (R := k)) := by
    intro a b h
    simpa using congrArg (fun w : W => w.coeff 0) h
  refine ⟨algebraMap W K (WittVector.teichmuller p u),
    (hu.map_of_injective hi).map_of_injective (IsFractionRing.injective W K), ?_⟩
  rw [← map_pow, ← map_pow]
  change IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K) (WittVector.frobeniusEquiv p k) _ = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  ext i
  rw [WittVector.frobeniusEquiv_apply, WittVector.coeff_frobenius_charP]
  cases i with
  | zero => simp only [WittVector.teichmuller_coeff_zero]
  | succ i => rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos i), WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos i), zero_pow (Fact.out : p.Prime).ne_zero]

section
variable {p r : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]

private theorem distinctOnRoot (hr : 0 < r) (s : K ≃ₐ[ℚ_[p]] K)
    {z : K} (hz : IsPrimitiveRoot z (p ^ r - 1)) (hs : s z = z ^ p)
    {J : Type} [Field J] [Algebra ℚ_[p] J] (f : J →ₐ[ℚ_[p]] K)
    {a : J} (ha : IsPrimitiveRoot a (p ^ r - 1)) :
    Function.Injective (fun i : Fin r => (s ^ i.val).toAlgHom.comp f) := by
  have hp := (Fact.out : p.Prime).one_lt
  have : NeZero (p ^ r - 1) := ⟨by have := one_lt_pow₀ hp hr.ne'; omega⟩
  have hf : IsPrimitiveRoot (f a) (p ^ r - 1) := ha.map_of_injective f.injective
  obtain ⟨l, _, hl⟩ := hz.eq_pow_of_pow_eq_one hf.pow_eq_one
  have he : s (f a) = f a ^ p := by rw [← hl, map_pow, hs, ← pow_mul, mul_comm, pow_mul]
  have hpow (i : ℕ) : (s ^ i) (f a) = f a ^ (p ^ i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, he, ← pow_mul, pow_succ']
  intro i j h
  by_cases h1 : r = 1
  · subst r; exact Subsingleton.elim _ _
  have bound (i : Fin r) : p ^ i.val < p ^ r - 1 := by
    have hb : 1 < p ^ (r - 1) := one_lt_pow₀ hp (by omega)
    have ht := Nat.mul_le_mul_left (p ^ (r - 1)) (show 2 ≤ p by omega)
    rw [← pow_succ, Nat.sub_add_cancel hr] at ht
    have := pow_le_pow_right₀ hp.le (show i.val ≤ r - 1 by omega)
    omega
  have e : (s ^ i.val) (f a) = (s ^ j.val) (f a) := DFunLike.congr_fun h a
  rw [hpow, hpow] at e
  exact Fin.ext ((pow_right_strictMono₀ hp).injective (hf.pow_inj (bound i) (bound j) e))

private theorem rootEmbedding (hr : 0 < r) (s : K ≃ₐ[ℚ_[p]] K)
    {z : K} (hz : IsPrimitiveRoot z (p ^ r - 1)) (hs : s z = z ^ p)
    {J : Type} [Field J] [Algebra ℚ_[p] J] [Module.Finite ℚ_[p] J]
    (hd : Module.finrank ℚ_[p] J = r) {a : J} (ha : IsPrimitiveRoot a (p ^ r - 1)) :
    Nonempty (J →ₐ[ℚ_[p]] K) := by
  have : NeZero (p ^ r - 1) := ⟨by have := one_lt_pow₀ (Fact.out : p.Prime).one_lt hr.ne'; omega⟩
  let Ω := AlgebraicClosure K
  let j : J →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  let v := IsScalarTower.toAlgHom ℚ_[p] K Ω
  let T := IntermediateField.comap j v.fieldRange
  have hat : a ∈ T := by
    have hv : IsPrimitiveRoot (v z) (p ^ r - 1) := hz.map_of_injective v.injective
    obtain ⟨i, _, hi⟩ := hv.eq_pow_of_pow_eq_one (ξ := j a) (by rw [← map_pow, ha.pow_eq_one, map_one])
    exact ⟨z ^ i, (map_pow v z i).trans hi⟩
  let f : T →ₐ[ℚ_[p]] K := (AlgEquiv.ofInjectiveField v).symm.toAlgHom.comp
    ((j.comp T.val).codRestrict v.range fun x => x.property)
  have ht : IsPrimitiveRoot (⟨a, hat⟩ : T) (p ^ r - 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := T.val) ha T.val.injective
  have hcard := Nat.card_le_card_of_injective _ (distinctOnRoot hr s hz hs f ht)
  rw [Nat.card_fin] at hcard
  have he : Module.finrank ℚ_[p] T = Module.finrank ℚ_[p] J := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := T.val.toLinearMap) T.val.injective) ?_
    rw [hd]
    exact hcard.trans (card_algHom_le_finrank ℚ_[p] T K)
  have sur : Function.Surjective T.val :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.val.toLinearMap) he).mp
      T.val.injective
  exact ⟨f.comp (AlgEquiv.ofBijective T.val ⟨T.val.injective, sur⟩).symm.toAlgHom⟩

end

theorem virtualWittOrbit {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (k : Type) [Field k] [CharP k p] [PerfectRing k p] [IsAlgClosed k] :
    VirtualWittOrbitStatement U k := by
  let K := FractionRing (WittVector p k)
  let : Algebra ℚ_[p] K := (padicToWittFraction p k).toAlgebra
  let s : K ≃ₐ[ℚ_[p]] K := { WittVector.FractionRing.frobenius p k with
    commutes' := fun c => frobenius_padicToWittFraction p k c }
  have := U.cyclic.1
  obtain ⟨a, ha⟩ := unramifiedRoot U
  obtain ⟨z, hz, hs⟩ := wittRoot p U.cyclic.pos k
  obtain ⟨f⟩ := rootEmbedding U.cyclic.pos s hz hs U.cyclic.2.1 ha
  let A (i : Fin r) := (s ^ i.val).toAlgHom.comp f
  let B (i : Fin r) := f.comp (U.frobenius ^ i.val).toAlgHom
  have hcard : Nat.card (U.field.Carrier →ₐ[ℚ_[p]] K) ≤ Nat.card (Fin r) := by
    rw [Nat.card_fin]
    exact (card_algHom_le_finrank ℚ_[p] U.field.Carrier K).trans_eq U.cyclic.2.1
  have hA : Function.Bijective A := (distinctOnRoot U.cyclic.pos s hz hs f ha).bijective_of_nat_card_le hcard
  have hB : Function.Injective B := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := U.frobenius) (show i.val < _ by rw [U.cyclic.2.2.2.1]; exact i.isLt)
      (show j.val < _ by rw [U.cyclic.2.2.2.1]; exact j.isLt)
    exact AlgEquiv.ext fun x => f.injective (DFunLike.congr_fun h x)
  let eB := Equiv.ofBijective B (hB.bijective_of_nat_card_le hcard)
  refine ⟨f, (Equiv.ofBijective A hA).trans eB.symm, fun i x => ?_⟩
  have e : (s ^ i.val) (f x) = f ((U.frobenius ^ (eB.symm (A i)).val) x) :=
    DFunLike.congr_fun (eB.apply_symm_apply (A i)).symm x
  rw [AlgEquiv.coe_pow] at e
  exact e

end Langlands.Shimura.PEL.KottwitzPointCount
