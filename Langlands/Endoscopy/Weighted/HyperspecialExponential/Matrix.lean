import Langlands.LinearAlgebra.DivisionMatrixIntegerConjugation
import Langlands.LinearAlgebra.BoundedMatrixPowers
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.ResidueNormalization
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # The integral matrix criterion for an exponential pair -/

noncomputable section

open ValuativeRel Filter Topology Polynomial

namespace Langlands.Endoscopy.Weighted

open CharZeroLocalField Langlands.LinearAlgebra LocalField FML

universe u

namespace IntegralExponential

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) F
open Langlands.AlgebraicGeometry.PointTopology

private theorem bounded_powers {A : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0)) :
    ∃ b : F, b ≠ 0 ∧ ∀ k : ℕ, ∀ i j, (A ^ k) i j ≤ᵥ b := by
  let C := insert (0 : Mat) (Set.range (fun n : ℕ => A ^ n))
  have hc : IsCompact C := ha.isCompact_insert_range
  let D : Set F := ⋃ i : Fin d, ⋃ j : Fin d, (fun a : Mat => a i j) '' C
  have hd : IsCompact D := isCompact_iUnion fun i => isCompact_iUnion fun j =>
    hc.image (by fun_prop)
  obtain ⟨b, hb, h⟩ := IsCompact.exists_valuative_bound hd
  exact ⟨b, hb, fun k i j => h _ (Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨j, ⟨A ^ k, Set.mem_insert_of_mem _ ⟨k, rfl⟩, rfl⟩⟩⟩)⟩

theorem reduction_nilpotent {Y : Matrix (Fin d) (Fin d) 𝒪[F]}
    (ha : Tendsto (fun n : ℕ => ((algebraMap 𝒪[F] F).mapMatrix Y) ^ n) atTop (𝓝 0)) :
    IsNilpotent ((IsLocalRing.residue 𝒪[F]).mapMatrix Y) := by
  have ho : IsOpen {x : F | valuation F x < 1} := by
    rw [← map_one (valuation F)]
    simpa only [Valuation.restrict_lt_iff] using
      (valuation F).isOpen_ball ((valuation F).restrict (1 : F))
  have h (i j : Fin d) : ∀ᶠ n : ℕ in atTop, IsLocalRing.residue 𝒪[F] ((Y ^ n) i j) = 0 := by
    have he := ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha i)) j).eventually
      (ho.mem_nhds (show (0 : F) ∈ _ by simp))
    filter_upwards [he] with n hn
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal]
    apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
    rw [← map_pow] at hn
    exact hn
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => eventually_all.mpr (h i)).exists
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact Matrix.ext hn

private theorem small_coeff {A : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (i : ℕ) (hi : i < d) : 0 < ord F (A.charpoly.coeff i) := by
  have hb := bounded_powers ha
  obtain ⟨u, hu⟩ := DivisionMatrixIntegerConjugation.exists_units_conj_integral_of_aeval
    (v := valuation F) A A.charpoly A.charpoly_monic
    (fun j => (valuation F).vle_one_iff.mp (charpoly_coeff_vle_one_of_bounded_powers A hb j))
    A.aeval_self_charpoly
  let Y : Matrix (Fin d) (Fin d) 𝒪[F] := fun i j => ⟨((u : Mat) * A * (↑u⁻¹ : Mat)) i j, hu i j⟩
  have hY : (algebraMap 𝒪[F] F).mapMatrix Y = (u : Mat) * A * (↑u⁻¹ : Mat) := rfl
  have ht : Tendsto (fun n : ℕ => ((algebraMap 𝒪[F] F).mapMatrix Y) ^ n) atTop (𝓝 0) := by
    simp only [hY, Units.conj_pow]
    simpa using ((tendsto_const_nhds (x := (↑u : Mat))).mul ha).mul
      (tendsto_const_nhds (x := (↑u⁻¹ : Mat)))
  have hred : (Y.map (IsLocalRing.residue 𝒪[F])).charpoly = X ^ d := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (reduction_nilpotent ht)
    simpa using sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp h)
  have hp : (Y.map (algebraMap 𝒪[F] F)).charpoly = A.charpoly := by
    change ((algebraMap 𝒪[F] F).mapMatrix Y).charpoly = _
    rw [hY, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  rw [← hp, Matrix.charpoly_map, coeff_map]
  apply (mem_maximalIdeal_iff_ord_pos F _).mp
  rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, ← Matrix.charpoly_map, hred,
    coeff_X_pow, ite_eq_right (by omega)]

local notation "S[" A "]" => Algebra.adjoin 𝒪[F] ({A} : Set Mat)

private theorem smul_mem {A B : Mat} {x y : F} (hy : y ≠ 0) (h : ord F y ≤ ord F x)
    (hb : B ∈ S[A]) : (x / y) • B ∈ S[A] := by
  have hx : x / y ∈ 𝒪[F] :=
    (valuation F).vle_one_iff.mp ((div_vle_one_iff hy).mpr ((ord_le_ord_iff F _ _).mp h))
  exact (S[A]).smul_mem hb (⟨x / y, hx⟩ : 𝒪[F])

private theorem one_le_of_pos_ord {t : WithTop ℤ} (ht : 0 < t) : 1 ≤ t := by
  cases t with
  | top => simp
  | coe n => norm_cast at ht ⊢

private theorem scaled_pow_mem {A : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0)) :
    (LocalField.uniformizer F)⁻¹ • A ^ d ∈ S[A] := by
  have hsum : A ^ d = -∑ j ∈ Finset.range d, A.charpoly.coeff j • A ^ j := by
    have h := A.aeval_self_charpoly
    rw [A.charpoly_monic.as_sum, map_add, map_sum] at h
    simp only [map_pow, aeval_X, aeval_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hsum, smul_neg, Finset.smul_sum]
  apply (S[A]).neg_mem
  refine (S[A]).sum_mem fun j hj => ?_
  rw [smul_smul, mul_comm, ← div_eq_mul_inv]
  apply smul_mem (LocalField.uniformizer_ne_zero F) _ ((S[A]).pow_mem (Algebra.self_mem_adjoin_singleton _ _) j)
  rw [LocalField.ord_uniformizer]
  exact one_le_of_pos_ord (small_coeff ha j (Finset.mem_range.mp hj))

variable [CharZero F] {e : ℕ}

omit [CharZero F] in
private theorem ord_factorial (he : ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ)) (m : ℕ) :
    ord F (m.factorial : F) =
      ord F (LocalField.uniformizer F ^ (e * padicValNat (residueChar F) m.factorial)) := by
  let p := residueChar F
  let v := padicValNat p m.factorial
  obtain ⟨a, ha⟩ := (pow_padicValNat_dvd : p ^ v ∣ m.factorial)
  have hna : ¬ p ∣ a := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero m)
    rw [pow_succ]
    conv_rhs => rw [ha]
    exact mul_dvd_mul_left _ h
  have h0 : ord F (a : F) = 0 := by
    have hh := valuation_natCast_eq_one F hna
    rw [← ord_one F]
    apply le_antisymm <;> rw [ord_le_ord_iff, (valuation F).vle_iff_le] <;> simp [hh]
  change _ = ord F (LocalField.uniformizer F ^ (e * v))
  conv_lhs => rw [ha, Nat.cast_mul, Nat.cast_pow, ord_mul, h0, add_zero, (ord F).map_pow]
  dsimp only [p]
  rw [he, (ord F).map_pow, LocalField.ord_uniformizer, ← WithTop.coe_nsmul]
  change ((↑(padicValNat (residueChar F) m.factorial • (e : ℤ))) : WithTop ℤ) = _
  rw [nsmul_eq_mul, mul_comm, ← Nat.cast_mul]
  rw [WithTop.coe_natCast, nsmul_one]

omit [CharZero F] in
private theorem factorial_bound (hp : d * e + 1 < residueChar F) {m : ℕ} (hm : 2 ≤ m) :
    d * (e * padicValNat (residueChar F) m.factorial) + 2 ≤ m := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero
    (residueChar F) (show m ≠ 0 by omega)
  generalize padicValNat (residueChar F) m.factorial = v at *
  by_cases hv : v = 0
  · simpa [hv] using hm
  have h' := Nat.mul_le_mul_right v (show d * e + 1 ≤ residueChar F - 1 by omega)
  rw [add_mul, one_mul, mul_assoc] at h'
  omega

private theorem term_mem {A : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (he : ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ))
    (hp : d * e + 1 < residueChar F) (n : ℕ) :
    (((n+2).factorial : F)⁻¹ • A ^ n) ∈ S[A] := by
  let t := e * padicValNat (residueChar F) (n+2).factorial
  have hdt : d * t ≤ n := Nat.le_of_add_le_add_right (factorial_bound hp (Nat.le_add_left 2 n))
  have hm := (S[A]).mul_mem ((S[A]).pow_mem (scaled_pow_mem ha) t)
    ((S[A]).pow_mem (Algebra.self_mem_adjoin_singleton _ _) (n - d * t))
  have hn : ((n+2).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h := smul_mem hn (ord_factorial he (n+2)).le hm
  rw [_root_.smul_pow, inv_pow, ← pow_mul, smul_mul_assoc, ← pow_add, Nat.add_sub_of_le hdt,
    smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero t
      (LocalField.uniformizer_ne_zero F)), mul_one] at h
  exact h

omit [CharZero F] in
private theorem compact_adjoin {A : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0)) :
    IsCompact (S[A] : Set Mat) := by
  have h : Module.Finite 𝒪[F] (S[A]) := Algebra.finite_adjoin_simple_of_isIntegral
    (isIntegral_matrix_of_bounded_powers A (bounded_powers ha))
  exact Submodule.isCompact_of_fg (N := (S[A]).toSubmodule) (Module.Finite.iff_fg.mp h)

private theorem remainder {A B : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (he : ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ))
    (hp : d * e + 1 < residueChar F)
    (hb : HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • A ^ n) B) :
    ∃ C ∈ S[A], B - 1 = A + A ^ 2 * C := by
  have h := (hasSum_nat_add_iff' 2).mpr hb
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    pow_zero, pow_one] at h
  have hm : B - (1 + A) ∈ (fun C : Mat => A ^ 2 * C) '' (S[A] : Set Mat) := by
    have hc : Continuous fun C : Mat => A ^ 2 * C := continuous_const.mul continuous_id
    apply ((compact_adjoin ha).image hc).isClosed.mem_of_tendsto h
    refine Eventually.of_forall fun s => ⟨∑ n ∈ s, ((n+2).factorial : F)⁻¹ • A ^ n,
      (S[A]).sum_mem fun n _ => term_mem ha he hp n, ?_⟩
    simp only [Finset.mul_sum, mul_smul_comm, ← pow_add, Nat.add_comm 2]
  obtain ⟨C, hC, heq⟩ := hm
  change A ^ 2 * C = _ at heq
  exact ⟨C, hC, by rw [heq]; abel⟩

local notation "T" => AlgHom.range (AlgHom.mapMatrix (m := Fin d) (Algebra.ofId 𝒪[F] F))

omit [CharZero F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem mem_iff {A : Mat} : A ∈ T ↔ ∀ i j, A i j ∈ 𝒪[F] := by
  constructor
  · rintro ⟨Y, rfl⟩ i j
    exact (Y i j).2
  · exact fun h => ⟨fun i j => ⟨A i j, h i j⟩, rfl⟩

omit [CharZero F] in
private theorem descent {A Z : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (step : ∀ k : ℕ, ∃ C ∈ S[A], A ^ k * Z + A ^ (k+1) * C * Z ∈ T) :
    ∀ k : ℕ, A ^ k * Z ∈ T := by
  have ht : Tendsto (fun n : ℕ => A ^ n * Z) atTop (𝓝 0) := by
    simpa using ha.mul (tendsto_const_nhds (x := Z))
  have hi (i j : Fin d) : ∀ᶠ n : ℕ in atTop, (A ^ n * Z) i j ∈ 𝒪[F] :=
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i)) j).eventually
      ((valuation F).isOpen_integer.mem_nhds (𝒪[F]).zero_mem)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.mpr fun i => eventually_all.mpr (hi i))
  have h : ∀ m ≥ N, A ^ m * Z ∈ T := fun m hm => mem_iff.mpr (hN m hm)
  clear hN
  induction N with
  | zero => exact fun k => h k (Nat.zero_le _)
  | succ k ih =>
    apply ih
    intro m hm
    rcases hm.eq_or_lt with rfl | hlt
    · obtain ⟨C, hC, hs⟩ := step k
      have hc : A ^ (k+1) * C * Z ∈ T := by
        clear hs
        change C ∈ (S[A]).toSubmodule at hC
        rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure] at hC
        induction hC using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          rw [← pow_add]
          exact h _ (Nat.le_add_right _ _)
        | zero => simp
        | add x y _ _ hx hy =>
          rw [mul_add, add_mul]
          exact (T).add_mem hx hy
        | smul r x _ hx =>
          rw [mul_smul_comm, smul_mul_assoc]
          exact (T).smul_mem hx r
      simpa using (T).sub_mem hs hc
    · exact h m hlt

omit [CharZero F] in
private theorem descend_generator {A B C : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (hc : C ∈ S[A]) (heq : B - 1 = A + A ^ 2 * C) (hb : B ∈ T) : A ∈ T := by
  let D := 1 + A * C
  have hd : D ∈ S[A] := (S[A]).add_mem (S[A]).one_mem
    ((S[A]).mul_mem (Algebra.self_mem_adjoin_singleton _ _) hc)
  have hf : B - 1 = A * D := by rw [heq]; simp [D, mul_add, sq, mul_assoc]
  suffices ∀ k : ℕ, A ^ k * (1 : Mat) ∈ T by simpa using this 1
  apply descent ha
  intro k
  let P := ∑ j ∈ Finset.range k, D ^ j
  have hp : P ∈ S[A] := (S[A]).sum_mem fun j _ => (S[A]).pow_mem hd j
  refine ⟨C * P, (S[A]).mul_mem hc hp, ?_⟩
  have hg : A * C * P = D ^ k - 1 := by
    simpa only [D, add_sub_cancel_left, P] using mul_geom_sum D k
  have hpow := (T).pow_mem ((T).sub_mem hb (T).one_mem) k
  rw [hf, (Algebra.commute_of_mem_adjoin_self hd).mul_pow] at hpow
  rw [mul_one, mul_one, pow_succ, mul_assoc, ← mul_assoc A, hg, mul_sub, mul_one]
  simpa using hpow

omit [CharZero F] in
private theorem descend_inverse {A B C Z : Mat} (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (hc : C ∈ S[A]) (heq : B - 1 = A + A ^ 2 * C) (ha' : A ∈ T) (hz : B * Z = 1) :
    Z ∈ T := by
  have hf : B = 1 + A * (1 + A * C) := by
    rw [← sub_add_cancel B 1, heq, add_comm]
    simp [mul_add, sq, mul_assoc]
  suffices ∀ k : ℕ, A ^ k * Z ∈ T by simpa using this 0
  apply descent ha
  intro k
  refine ⟨1 + A * C, (S[A]).add_mem (S[A]).one_mem
    ((S[A]).mul_mem (Algebra.self_mem_adjoin_singleton _ _) hc), ?_⟩
  rw [pow_succ, mul_assoc (A ^ k) A, mul_assoc (A ^ k), ← mul_add, ← one_add_mul,
    ← hf, hz, mul_one]
  exact (T).pow_mem ha' _

/-- For an exponential pair in the indicated residue characteristic, entrywise
integrality of the generator is equivalent to integrality of the group matrix
and its inverse. -/
theorem integral_iff {A : Mat} {B : (Mat)ˣ}
    (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0))
    (he : ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ))
    (hp : d * e + 1 < residueChar F)
    (hb : HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • A ^ n) (B : Mat)) :
    (∀ i j, A i j ∈ 𝒪[F]) ↔
      (∀ i j, (B : Mat) i j ∈ 𝒪[F]) ∧ (∀ i j, (↑B⁻¹ : Mat) i j ∈ 𝒪[F]) := by
  obtain ⟨C, hc, heq⟩ := remainder ha he hp hb
  rw [← mem_iff, ← mem_iff, ← mem_iff]
  refine ⟨fun h => ⟨?_, descend_inverse ha hc heq h (Units.mul_inv B)⟩,
    fun h => descend_generator ha hc heq h.1⟩
  have hle : S[A] ≤ T := Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
  rw [← sub_add_cancel (B : Mat) 1, heq]
  exact (T).add_mem ((T).add_mem h ((T).mul_mem ((T).pow_mem h _) (hle hc))) (T).one_mem

omit [CharZero F] in
/-- In dimension one topological nilpotence already gives integrality. -/
theorem integral_fin_one {A : Matrix (Fin 1) (Fin 1) F}
    (ha : Tendsto (fun n : ℕ => A ^ n) atTop (𝓝 0)) :
    ∀ i j, A i j ∈ 𝒪[F] := by
  intro i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← Matrix.det_fin_one A,
    Matrix.det_eq_sign_charpoly_coeff]
  have h : A.charpoly.coeff 0 ∈ 𝒪[F] := (valuation F).vle_one_iff.mp
    (charpoly_coeff_vle_one_of_bounded_powers A (bounded_powers ha) _)
  exact (𝒪[F]).mul_mem ((𝒪[F]).pow_mem ((𝒪[F]).neg_mem (𝒪[F]).one_mem) _) h

end IntegralExponential

end Langlands.Endoscopy.Weighted

