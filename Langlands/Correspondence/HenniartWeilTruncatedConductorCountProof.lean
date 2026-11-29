import Langlands.Correspondence.HenniartWeilTameReductionProof
import Langlands.Correspondence.HenniartWeilConductorCountStepProof
import Langlands.Correspondence.HenniartTameOrbitCount
import Langlands.Weil.Local.DegreeFrobenius

/-!
# The truncated Théorème 1.3 from (LD): proof

`weilTruncatedConductorCount` proves `WeilTruncatedConductorCountStatement`: assuming (LD),
`C_K(k + 1, j) = (q_K - 1) q_K^j` for every p-adic field `K` and all `j < (k + 1) e_K`.
This is the truncated form of Henniart (1988), Proposition 4.3, used in the proof of
Proposition `prop:LDcount`(c) of the numerical LLC route note.

The helper lemmas in `TruncatedConductorCount` are the base value `C_K(k + 1, 0) = q_K - 1`
(Henniart 1988, §3.2), the difference identity for `C_K(k + 1, j + 1) - C_K(k + 1, j)` written
additively in `ℕ∞`, and its comparison under (LD) with the same identity in rank `k + 1 + t`.
The main theorem combines them with `weilConductorCountStep` (Corollaire 1.4) and
`weilTameReduction` by induction on `r` and then on `j` for the ranks `p ^ r`.
-/

noncomputable section

namespace Langlands.Henniart

universe uK uW

namespace TruncatedConductorCount

open Weil.Local FiniteRepresentation Clifford WildInertia
open VirtualRepresentation.LocalWeil.Ramification

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)

/-- A type of inertia fixed by conjugation by a degree-one Weil element and of break at most
zero has rank one. -/
theorem finrank_eq_one_of_inertiaBreak_nonpos (φ : localWeilGroup K)
    (hφ : localDegreeInt K φ = 1) (B : TypeObj.{uK, uW} (localInertia K))
    (hB : typePullback (TameTypes.frobConj K φ) (typeClass B) = typeClass B)
    (hb : Numerical.inertiaBreak K B.1.representation ≤ 0) :
    Module.finrank ℂ B.1 = 1 := by
  have hφ' := TameOrbit.localDegree_eq_of_int K hφ
  have hne := (TameTypes.exists_nat_of_fixed K φ hφ' B hB).2
  have hab := commutatorsIn_wildIn K
  have hcyc := cyclicOpenQuotients_wildIn K
  have htriv := (TameOrbit.inertiaBreak_le_iff K hne le_rfl).mp hb
  have hBo : IsOpen (B.1.representation.ker : Set (localInertia K)) :=
    (isContinuous_iff_isOpen_ker B.1).mp B.2.1
  have hle : wildIn K ≤ B.1.representation.ker :=
    TameOrbit.wildIn_le_of_isClosed K (Subgroup.isClosed_of_isOpen _ hBo) fun v hv w hw =>
      htriv v hv w hw
  obtain ⟨A, hA⟩ := exists_over (N := wildIn K) B
  have hAt := (trivial_iff_of_over hab hcyc B A hA (wildIn K) le_rfl).mp
    (fun m hm => hle hm)
  have hA1 : ∀ n, A.1.representation n = 1 := fun n => hAt n n.2
  obtain ⟨e⟩ := (wildClass_eq_iff _ _).mp (TameOrbit.wildClass_eq_triv K A hA1)
  have hover : Over (wildIn K) B (TameOrbit.trivObj.{uK, uW} K) :=
    over_of_equiv (Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun _ => rfl) e hA
  exact ((TameOrbit.over_trivObj_iff K B hne).mp hover).1

/-- Henniart (1988), §3.2: `C_K(k + 1, 0) = q_K - 1` for every rank `k + 1`. -/
theorem weilConductorCount_zero (k : ℕ) :
    Numerical.weilConductorCount.{uK, uW} K k 0 =
      ((K.canonicalTopologicalData.residueCardinality - 1 : ℕ) : ℕ∞) := by
  let φ := localGeometricFrobenius K
  have hφ : localDegreeInt K φ = 1 := localDegreeInt_localGeometricFrobenius K
  have hφ' := TameOrbit.localDegree_eq_of_int K hφ
  have h1 : Numerical.weilConductorCount.{uK, uW} K k 0 =
      Numerical.weilConductorCount.{uK, uW} K 0 0 := by
    rw [TameTypes.weilConductorCount_eq K φ hφ' k 0, TameTypes.weilConductorCount_eq K φ hφ' 0 0]
    congr 1
    ext x
    induction x using Quotient.inductionOn with
    | h B =>
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      change (typePullback (TameTypes.frobConj K φ) (typeClass B) = typeClass B ∧
          Module.finrank ℂ B.1 ∣ k + 1 ∧
          ((k + 1 : ℕ) : ℝ) * Numerical.inertiaBreak K B.1.representation ≤ ((0 : ℕ) : ℝ)) ↔
        (typePullback (TameTypes.frobConj K φ) (typeClass B) = typeClass B ∧
          Module.finrank ℂ B.1 ∣ 0 + 1 ∧
          ((0 + 1 : ℕ) : ℝ) * Numerical.inertiaBreak K B.1.representation ≤ ((0 : ℕ) : ℝ))
      constructor
      · rintro ⟨hfix, -, hb⟩
        have hb' : Numerical.inertiaBreak K B.1.representation ≤ 0 := by
          by_contra h
          have := mul_pos hk (lt_of_not_ge h)
          push_cast at hb this
          linarith
        refine ⟨hfix, ?_, ?_⟩
        · rw [finrank_eq_one_of_inertiaBreak_nonpos K φ hφ B hfix hb']
        · simpa using hb'
      · rintro ⟨hfix, h1, hb⟩
        refine ⟨hfix, ?_, ?_⟩
        · rw [Nat.dvd_one.mp h1]
          exact one_dvd _
        · have hb' : Numerical.inertiaBreak K B.1.representation ≤ 0 := by simpa using hb
          have := mul_nonpos_of_nonneg_of_nonpos hk.le hb'
          simpa using this
  rw [h1]
  have h := (weilRankOneCount.{uK, uW} p K).1
  unfold Numerical.weilConductorCount
  simpa using h

/-- Difference identity: passing from `j` to `j + 1` in `C_K(k + 1, ·)` adds the counts
`T_K((k + 1)/m, (j + 1)/m)` over the common divisors `m` of `k + 1` and `j + 1`. -/
theorem weilConductorCount_succ (k j : ℕ) :
    Numerical.weilConductorCount.{uK, uW} K k (j + 1) =
      Numerical.weilConductorCount.{uK, uW} K k j +
        ∑ m ∈ (k + 1).divisors.filter (· ∣ j + 1),
          Numerical.weilTwistIrreducibleCount.{uK, uW} K ((k + 1) / m - 1) ((j + 1) / m) := by
  unfold Numerical.weilConductorCount
  conv_rhs => arg 2; rw [Finset.sum_filter, ← Nat.sum_div_divisors]
  rw [← Finset.sum_add_distrib]
  generalize hN : k + 1 = N
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_divisors hd
  have hdm : d * m ≠ 0 := by omega
  have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hdm)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hdm)
  rw [Nat.mul_div_cancel_left m hd0, Nat.mul_div_cancel d hm0, Nat.mul_div_mul_left j m hd0,
    Nat.mul_div_mul_left (j + 1) m hd0, Nat.succ_div]
  split_ifs with h
  · rw [Finset.sum_range_succ]
  · simp

/-- Under (LD), for `1 ≤ t < (k + 1) e_K` the sum of the difference identity in rank `k + 1`
equals the corresponding sum in rank `k + t + 1`. -/
theorem sum_eq_of_laumonDeligne (hLD : LaumonDeligneCountStatement.{uK, uW}) (k t : ℕ)
    (ht1 : 1 ≤ t) (ht : t < (k + 1) * K.canonicalTopologicalData.ramificationIndex) :
    ∑ m ∈ (k + 1).divisors.filter (· ∣ t),
        Numerical.weilTwistIrreducibleCount.{uK, uW} K ((k + 1) / m - 1) (t / m) =
      ∑ m ∈ (k + t + 1).divisors.filter (· ∣ t),
        Numerical.weilTwistIrreducibleCount.{uK, uW} K ((k + t + 1) / m - 1) (t / m) := by
  have hset : (k + 1).divisors.filter (· ∣ t) = (k + t + 1).divisors.filter (· ∣ t) := by
    ext m
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨⟨?_, by omega⟩, h2⟩
      rw [show k + t + 1 = (k + 1) + t by omega]
      exact Nat.dvd_add h1 h2
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨⟨?_, by omega⟩, h2⟩
      rw [show k + t + 1 = (k + 1) + t by omega] at h1
      exact (Nat.dvd_add_left h2).mp h1
  rw [hset]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finset.mem_filter, Nat.mem_divisors] at hm
  obtain ⟨⟨h1, -⟩, h2⟩ := hm
  have hmk : m ∣ k + 1 := by
    rw [show k + t + 1 = (k + 1) + t by omega] at h1
    exact (Nat.dvd_add_left h2).mp h1
  obtain ⟨a, rfl⟩ := h2
  obtain ⟨b, hb⟩ := hmk
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have ha : m * a / m = a := Nat.mul_div_cancel_left a hm0
  have hb' : (k + 1) / m = b := by rw [hb, Nat.mul_div_cancel_left b hm0]
  have hkt : (k + m * a + 1) / m = b + a := by
    rw [show k + m * a + 1 = m * (b + a) by rw [Nat.mul_add, ← hb]; ring,
      Nat.mul_div_cancel_left _ hm0]
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; omega
    · exact h
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  rw [ha, hb', hkt]
  have hlt : a < (b - 1 + 1) * K.canonicalTopologicalData.ramificationIndex := by
    rw [Nat.sub_add_cancel hb1]
    rw [hb, mul_assoc] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  rw [hLD p K (b - 1) a ha1 hlt]
  congr 1
  omega

end TruncatedConductorCount

open TruncatedConductorCount

/-- The truncated Théorème 1.3 (Henniart 1988, Proposition 4.3 in truncated form): assuming
(LD), `C_K(k + 1, j) = (q_K - 1) q_K^j` for every p-adic field `K` and all
`j < (k + 1) e_K`. -/
theorem weilTruncatedConductorCount : WeilTruncatedConductorCountStatement.{uK, uW} := by
  intro hLD p _ K k j hj
  have hp : p.Prime := Fact.out
  have hp1 : p ≠ 1 := hp.ne_one
  have hP : ∀ (r : ℕ) (L : PadicField.{uK} p) (j : ℕ),
      j < p ^ r * L.canonicalTopologicalData.ramificationIndex →
        Numerical.weilConductorCount.{uK, uW} L (p ^ r - 1) j =
          (((L.canonicalTopologicalData.residueCardinality - 1) *
              L.canonicalTopologicalData.residueCardinality ^ j : ℕ) : ℕ∞) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro L j hj
    have hpr : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    have he : 0 < L.canonicalTopologicalData.ramificationIndex :=
      L.canonicalTopologicalData.ramificationIndex_pos
    induction j with
    | zero =>
      rw [weilConductorCount_zero L (p ^ r - 1)]
      simp
    | succ j ihj =>
      have hCj := ihj (by omega)
      by_cases hdiv : p ^ r ∣ j + 1
      · obtain ⟨l, hl⟩ := hdiv
        have hl1 : 1 ≤ l := by
          rcases Nat.eq_zero_or_pos l with h | h
          · subst h; simp at hl
          · exact h
        calc Numerical.weilConductorCount.{uK, uW} L (p ^ r - 1) (j + 1)
            = Numerical.weilConductorCount.{uK, uW} L (p ^ r - 1) (p ^ r * l) := by rw [hl]
          _ = (L.canonicalTopologicalData.residueCardinality : ℕ∞) *
                Numerical.weilConductorCount.{uK, uW} L (p ^ r - 1) (p ^ r * l - 1) :=
              weilConductorCountStep.{uK, uW} p L r l hl1
          _ = (L.canonicalTopologicalData.residueCardinality : ℕ∞) *
                Numerical.weilConductorCount.{uK, uW} L (p ^ r - 1) j := by
              rw [show p ^ r * l - 1 = j by omega]
          _ = _ := by
              rw [hCj, ← Nat.cast_mul]
              congr 1
              ring
      · have hjr : j + 1 < (p ^ r - 1 + 1) * L.canonicalTopologicalData.ramificationIndex := by
          rw [Nat.sub_add_cancel hpr]
          exact hj
        have hcmp := sum_eq_of_laumonDeligne L hLD (p ^ r - 1) (j + 1) (by omega) hjr
        obtain ⟨v, m, hm, hM⟩ :=
          Nat.exists_eq_pow_mul_and_not_dvd (n := p ^ r - 1 + (j + 1) + 1) (by omega) p hp1
        have hvr : v < r := by
          by_contra hv
          apply hdiv
          have h1 : p ^ r ∣ p ^ r - 1 + (j + 1) + 1 :=
            hM ▸ Dvd.dvd.mul_right (pow_dvd_pow p (not_lt.mp hv)) m
          rw [show p ^ r - 1 + (j + 1) + 1 = p ^ r + (j + 1) by omega] at h1
          exact (Nat.dvd_add_right (dvd_refl _)).mp h1
        have htame := weilTameReduction.{uK, uW} p L v m hm
          (fun r' hr' L' _ _ _ _ j' hj' => ih r' (by omega) L' j' hj')
        have hk : p ^ v * m - 1 = p ^ r - 1 + (j + 1) := by omega
        have hlt : j + 1 < p ^ v * m * L.canonicalTopologicalData.ramificationIndex := by
          rw [← hM]
          nlinarith
        have hT0 := htame j (by omega)
        have hT1 := htame (j + 1) hlt
        rw [hk] at hT0 hT1
        rw [weilConductorCount_succ, hcmp, hCj, ← hT0, ← weilConductorCount_succ, hT1]
  obtain ⟨r, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k + 1) (by omega) p hp1
  have h := weilTameReduction.{uK, uW} p K r m hm
    (fun r' _ L _ _ _ _ j' hj' => hP r' L j' hj') j (by rw [← hn]; exact hj)
  rwa [show p ^ r * m - 1 = k by omega] at h

end Langlands.Henniart
