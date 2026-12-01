import Langlands.KTheory.MooreSymbol.PowerGrades
import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.FieldTheory.Finite.Basic

/-!
# Neighbourhoods of one, roots and Teichmüller lifts in principal unit levels

The unit levels `U_j` form a basis of neighbourhoods of `1` in `Fˣ`. By the inverse function
theorem, if `N ≠ 0` in `F` then every sufficiently deep level consists of `N`-th powers of
elements of `U_j`. Combined with the graded coordinates this gives the root statements of
Milnor's Lemmas A.3 and A.4 that are used later: elements of `U_j` have `m`-th roots in `U_j`
for `m` prime to the residue characteristic, elements of `U_(j+e)` have `p`-th roots in `U_j`
when `(p - 1) * j > e = v(p)`, and every nonzero residue class has a lift of multiplicative
order dividing `q - 1`.
-/

noncomputable section

namespace Langlands.KTheory.MooreSymbol

open ValuativeRel Langlands.ClassFieldTheory.Local Filter Topology
open scoped WithZero

universe u

section Normed

/-- Over a complete nontrivially normed field, if `N ≠ 0` in the field then the `N`-th power
map on units sends neighbourhoods of `1` to neighbourhoods of `1`. -/
theorem image_pow_mem_nhds_one_of_natCast_ne_zero {K : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] {N : ℕ} (hN : (N : K) ≠ 0) {W : Set Kˣ} (hW : W ∈ 𝓝 (1 : Kˣ)) :
    (fun x : Kˣ => x ^ N) '' W ∈ 𝓝 (1 : Kˣ) := by
  have hderiv : HasStrictDerivAt (fun x : K => x ^ N) ((N : K) * 1 ^ (N - 1)) 1 :=
    hasStrictDerivAt_pow N 1
  have hne : (N : K) * 1 ^ (N - 1) ≠ 0 := by simpa using hN
  have hmap : map (fun x : K => x ^ N) (𝓝 1) = 𝓝 1 := by
    simpa using hderiv.map_nhds_eq hne
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Units.val_one] at hW
  obtain ⟨W', hW', hW'W⟩ := hW
  have himage : (fun x : K => x ^ N) '' (W' ∩ {x | x ≠ 0}) ∈ 𝓝 (1 : K) := by
    rw [← hmap]
    exact image_mem_map (inter_mem hW' (isOpen_ne.mem_nhds one_ne_zero))
  have hpre : (Units.val : Kˣ → K) ⁻¹' ((fun x : K => x ^ N) '' (W' ∩ {x | x ≠ 0})) ∈
      𝓝 (1 : Kˣ) :=
    Units.continuous_val.continuousAt.preimage_mem_nhds (by rw [Units.val_one]; exact himage)
  refine mem_of_superset hpre ?_
  rintro u ⟨x, ⟨hxW, hx⟩, hxu⟩
  exact ⟨Units.mk0 x hx, hW'W hxW, Units.ext (by simpa using hxu)⟩

end Normed

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "ν" => discreteLocalValuation F

section Topology

theorem localNorm_le_iff (x y : F) :
    letI := LocalGalois.localNormedField F
    ‖x‖ ≤ ‖y‖ ↔ ν x ≤ ν y := by
  let := LocalGalois.localNormedField F
  exact (LocalGalois.localNormedField_le F x y).trans
    ((Valuation.vle_iff_le (valuation F)).symm.trans (Valuation.vle_iff_le ν))

/-- Every unit level is a neighbourhood of `1` in `Fˣ`. -/
theorem unitLevel_mem_nhds (j : ℕ) : (unitLevel F j : Set Fˣ) ∈ 𝓝 (1 : Fˣ) := by
  let := LocalGalois.localNormedField F
  let π := localUniformizer F
  have hπ : IsUniformizer F π := isUniformizer_localUniformizer
  have hpos : 0 < ‖(π : F) ^ (j + 1)‖ := norm_pos_iff.mpr (pow_ne_zero _ π.ne_zero)
  have hball : Metric.closedBall (1 : F) ‖(π : F) ^ (j + 1)‖ ∈ 𝓝 (1 : F) :=
    Metric.closedBall_mem_nhds 1 hpos
  have hpre : (Units.val : Fˣ → F) ⁻¹' Metric.closedBall (1 : F) ‖(π : F) ^ (j + 1)‖ ∈
      𝓝 (1 : Fˣ) :=
    Units.continuous_val.continuousAt.preimage_mem_nhds (by rw [Units.val_one]; exact hball)
  refine mem_of_superset hpre ?_
  intro x hx
  have hx' : ‖(x : F) - 1‖ ≤ ‖(π : F) ^ (j + 1)‖ := by
    simpa [dist_eq_norm] using hx
  rw [localNorm_le_iff, valuation_uniformizer_pow hπ] at hx'
  refine unitLevel_antitone (Nat.le_succ j) ?_
  exact (mem_unitLevel_iff_of_pos (Nat.succ_pos j)).mpr (by exact_mod_cast hx')

/-- The unit levels are cofinal among the neighbourhoods of `1` in `Fˣ`. -/
theorem exists_unitLevel_subset_of_mem_nhds {W : Set Fˣ} (hW : W ∈ 𝓝 (1 : Fˣ)) :
    ∃ M : ℕ, 1 ≤ M ∧ (unitLevel F M : Set Fˣ) ⊆ W := by
  let := LocalGalois.localNormedField F
  let π := localUniformizer F
  have hπ : IsUniformizer F π := isUniformizer_localUniformizer
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Units.val_one] at hW
  obtain ⟨W', hW', hW'W⟩ := hW
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW'
  have hπ1 : ‖(π : F)‖ < 1 := by
    have h : ¬ ‖(1 : F)‖ ≤ ‖(π : F)‖ := by
      rw [localNorm_le_iff, map_one, hπ]
      exact not_le.mpr (WithZero.exp_lt_one_iff.mpr (by norm_num))
    simpa using not_le.mp h
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hπ1
  refine ⟨M + 1, Nat.succ_pos M, fun x hx => hW'W (hεW ?_)⟩
  have hx' : ν ((x : F) - 1) ≤ ν ((π : F) ^ M) := by
    rw [valuation_uniformizer_pow hπ]
    exact hx.2.trans (WithZero.exp_le_exp.mpr (by omega))
  rw [← localNorm_le_iff, norm_pow] at hx'
  rw [Metric.mem_ball, dist_eq_norm]
  exact hx'.trans_lt hM

/-- If `N ≠ 0` in `F`, every element of a sufficiently deep unit level is the `N`-th power of
an element of `U_j`. -/
theorem exists_unitLevel_subset_pow {N : ℕ} (hN : (N : F) ≠ 0) (j : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x ∈ unitLevel F M, ∃ w ∈ unitLevel F j, w ^ N = x := by
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_complete F
  have h := image_pow_mem_nhds_one_of_natCast_ne_zero hN (unitLevel_mem_nhds j)
  obtain ⟨M, hM, hMW⟩ := exists_unitLevel_subset_of_mem_nhds h
  exact ⟨M, hM, fun x hx => hMW hx⟩

end Topology

section Induction

/-- Successive approximation over finitely many levels. -/
theorem unitLevel_le_sup_of_step {H : Subgroup Fˣ} {j₀ : ℕ}
    (h : ∀ j, j₀ ≤ j → unitLevel F j ≤ H ⊔ unitLevel F (j + 1)) {M : ℕ} (hM : j₀ ≤ M) :
    unitLevel F j₀ ≤ H ⊔ unitLevel F M := by
  induction M, hM using Nat.le_induction with
  | base => exact le_sup_right
  | succ M hM ih =>
    calc unitLevel F j₀ ≤ H ⊔ unitLevel F M := ih
      _ ≤ H ⊔ (H ⊔ unitLevel F (M + 1)) := sup_le_sup_left (h M hM) H
      _ = H ⊔ unitLevel F (M + 1) := by rw [← sup_assoc, sup_idem]

/-- If every level from `j₀` on is covered by `H` modulo the next level and some deeper level
lies in `H`, then `U_(j₀) ≤ H`. -/
theorem unitLevel_le_of_step {H : Subgroup Fˣ} {j₀ : ℕ}
    (h : ∀ j, j₀ ≤ j → unitLevel F j ≤ H ⊔ unitLevel F (j + 1)) {M : ℕ}
    (hM : unitLevel F M ≤ H) : unitLevel F j₀ ≤ H := by
  rcases le_total j₀ M with hjM | hMj
  · calc unitLevel F j₀ ≤ H ⊔ unitLevel F M := unitLevel_le_sup_of_step h hjM
      _ ≤ H := sup_le le_rfl hM
  · exact (unitLevel_antitone hMj).trans hM

end Induction

section Roots

theorem natCast_ne_zero_of_residue {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0) : (m : F) ≠ 0 := by
  intro h
  apply hm
  rw [← fieldResidue_natCast, h]
  exact fieldResidue_of_lt_one (by rw [map_zero]; exact zero_lt_one)

/-- The image of `U_j` under the `N`-th power map. -/
def powLevel (N j : ℕ) : Subgroup Fˣ :=
  (unitLevel F j).map (powMonoidHom N)

theorem mem_powLevel {N j : ℕ} {x : Fˣ} :
    x ∈ powLevel N j ↔ ∃ w ∈ unitLevel F j, w ^ N = x := by
  simp [powLevel]

theorem pow_mem_powLevel {N j : ℕ} {w : Fˣ} (hw : w ∈ unitLevel F j) :
    w ^ N ∈ powLevel N j :=
  mem_powLevel.mpr ⟨w, hw, rfl⟩

theorem mem_sup_of_div_mem {G : Type*} [CommGroup G] {H K : Subgroup G} {x y : G} (hy : y ∈ H)
    (hxy : x / y ∈ K) : x ∈ H ⊔ K := by
  rw [show x = y * (x / y) from (mul_div_cancel y x).symm]
  exact Subgroup.mul_mem_sup hy hxy

/-- For `m` prime to the residue characteristic and `j ≥ 1`, every element of `U_j` is an
`m`-th power of an element of `U_j` (Milnor, Lemma A.3). -/
theorem unitLevel_le_powLevel_of_residue {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    unitLevel F j ≤ powLevel m j := by
  let π := localUniformizer F
  have hπ : IsUniformizer F π := isUniformizer_localUniformizer
  obtain ⟨M, -, hM⟩ := exists_unitLevel_subset_pow (natCast_ne_zero_of_residue hm) j
  refine unitLevel_le_of_step (j₀ := j) (fun i hi x hx => ?_)
    (fun x hx => mem_powLevel.mpr (hM x hx))
  have hi1 : 1 ≤ i := hj.trans hi
  obtain ⟨w, hw, hwg⟩ := exists_grade_eq hπ hi1 (grade F π i x / m)
  refine mem_sup_of_div_mem (pow_mem_powLevel (unitLevel_antitone hi hw))
    (div_mem_unitLevel_succ_of_grade_eq hπ hi1 hx (pow_mem_unitLevel hw m) ?_)
  rw [grade_pow hπ hi1 hw, hwg, mul_div_cancel₀ _ hm]

/-- Let `e` be the order of `p`, so `ν p = exp (-e)`, with `e ≥ 1`. If `(p - 1) * j > e`, every
element of `U_(j+e)` is the `p`-th power of an element of `U_j` (Milnor, Lemma A.4). -/
theorem unitLevel_add_le_powLevel {p : ℕ} (hp : p.Prime) {e : ℕ}
    (he : ν (p : F) = WithZero.exp (-(e : ℤ))) {j : ℕ} (hj : 1 ≤ j) (hje : e < (p - 1) * j) :
    unitLevel F (j + e) ≤ powLevel p j := by
  let π := localUniformizer F
  have hπ : IsUniformizer F π := isUniformizer_localUniformizer
  have hp0 : (p : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact WithZero.exp_ne_zero he.symm
  obtain ⟨M, -, hM⟩ := exists_unitLevel_subset_pow hp0 j
  -- the unit `ε = p / π ^ e` has nonzero residue
  have hεv : ν ((p : F) / (π : F) ^ e) = 1 := by
    rw [map_div₀, valuation_uniformizer_pow hπ, he, div_self WithZero.exp_ne_zero]
  have hε : fieldResidue F ((p : F) / (π : F) ^ e) ≠ 0 :=
    (fieldResidue_ne_zero_iff hεv.le).mpr hεv
  refine unitLevel_le_of_step (j₀ := j + e) (fun i hi x hx => ?_)
    (fun x hx => mem_powLevel.mpr (hM x hx))
  obtain ⟨k, rfl⟩ : ∃ k, i = k + e := ⟨i - e, by omega⟩
  have hk : j ≤ k := by omega
  have hk1 : 1 ≤ k := hj.trans hk
  have hkp : k + e ≤ p * k := by
    have : (p - 1) * k ≥ (p - 1) * j := Nat.mul_le_mul_left _ hk
    have h2 : p * k = (p - 1) * k + k := by
      have := hp.one_lt
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp.pos)]
    omega
  obtain ⟨w, hw, hwg⟩ := exists_grade_eq hπ hk1
    (grade F π (k + e) x / fieldResidue F ((p : F) / (π : F) ^ e))
  obtain ⟨hwp, hwpg⟩ := pow_prime_mem_unitLevel_and_grade hp hπ hk1 (Nat.le_add_right k e)
    hkp (by rw [he, Nat.add_sub_cancel_left]) hw
  refine mem_sup_of_div_mem (pow_mem_powLevel (unitLevel_antitone hk hw))
    (div_mem_unitLevel_succ_of_grade_eq hπ (hk1.trans (Nat.le_add_right k e)) hx hwp ?_)
  have hlt : k + e < p * k := by
    have : (p - 1) * k ≥ (p - 1) * j := Nat.mul_le_mul_left _ hk
    have h2 : p * k = (p - 1) * k + k := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp.pos)]
    omega
  have hzero : fieldResidue F ((π : F) ^ (p * k - (k + e))) = 0 :=
    fieldResidue_of_lt_one (by
      rw [valuation_uniformizer_pow hπ]
      exact WithZero.exp_lt_one_iff.mpr (by omega))
  rw [hwpg, hzero, zero_mul, add_zero, Nat.add_sub_cancel_left, hwg, mul_div_cancel₀ _ hε]

end Roots

section Teichmuller

theorem valuation_eq_one_of_pow_eq_one {η : Fˣ} {N : ℕ} (hN : N ≠ 0) (h : η ^ N = 1) :
    ν (η : F) = 1 := by
  have h' : ν (η : F) ^ N = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, map_one]
  have hne : ν (η : F) ≠ 0 := (Valuation.ne_zero_iff ν).mpr η.ne_zero
  rw [← WithZero.exp_log hne, ← WithZero.exp_nsmul, WithZero.exp_eq_one] at h'
  rw [← WithZero.exp_log hne, (smul_eq_zero.mp h').resolve_left hN, WithZero.exp_zero]

/-- `q - 1` is nonzero in the residue field, where `q` is its order. -/
theorem card_residue_sub_one_ne_zero : ((Nat.card 𝓀[F] - 1 : ℕ) : 𝓀[F]) ≠ 0 := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite _
  have hqF : Nat.card 𝓀[F] = Fintype.card 𝓀[F] := Nat.card_eq_fintype_card
  have hq1 : 1 ≤ Nat.card 𝓀[F] := by
    rw [hqF]; exact Fintype.card_pos
  rw [Nat.cast_sub hq1, hqF, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

theorem one_lt_card_residue : 1 < Nat.card 𝓀[F] := Finite.one_lt_card

/-- A unit with `η ^ (q - 1) = 1` has valuation one. -/
theorem valuation_teichmuller {η : Fˣ} (hη : η ^ (Nat.card 𝓀[F] - 1) = 1) : ν (η : F) = 1 :=
  valuation_eq_one_of_pow_eq_one (by have := one_lt_card_residue (F := F); omega) hη

/-- Every nonzero residue class is the residue of a unit `η` with `η ^ (q - 1) = 1`, where
`q` is the order of the residue field (Milnor, Lemma A.3). -/
theorem exists_teichmuller (r : 𝓀[F]) (hr : r ≠ 0) :
    ∃ η : Fˣ, η ^ (Nat.card 𝓀[F] - 1) = 1 ∧ fieldResidue F (η : F) = r := by
  classical
  let _ : Fintype 𝓀[F] := Fintype.ofFinite _
  set q := Nat.card 𝓀[F] with hq
  have hqF : q = Fintype.card 𝓀[F] := Nat.card_eq_fintype_card
  have hqk : ((q - 1 : ℕ) : 𝓀[F]) ≠ 0 := card_residue_sub_one_ne_zero
  obtain ⟨c, hc, hcr⟩ := fieldResidue_surjective r
  have hcv : ν c = 1 := (fieldResidue_ne_zero_iff hc).mp (hcr ▸ hr)
  have hc0 : c ≠ 0 := by
    intro h; rw [h, map_zero] at hcv; exact zero_ne_one hcv
  let cu : Fˣ := Units.mk0 c hc0
  have hcq : cu ^ (q - 1) ∈ unitLevel F 1 := by
    rw [mem_unitLevel_iff_of_pos le_rfl]
    have hres : fieldResidue F ((cu ^ (q - 1) : Fˣ) - 1 : F) = 0 := by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0,
        fieldResidue_sub (by rw [map_pow, hcv, one_pow]) (by rw [map_one]),
        fieldResidue_pow hc, hcr, fieldResidue_one, hqF, FiniteField.pow_card_sub_one_eq_one r hr,
        sub_self]
    have hle : ν (((cu ^ (q - 1) : Fˣ) : F) - 1) ≤ 1 := by
      refine (discreteLocalValuation F).map_sub_le ?_ (by rw [map_one])
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hcv, one_pow]
    have hlt := (fieldResidue_eq_zero_iff hle).mp hres
    have := le_exp_of_lt_exp (n := 0) (by simpa using hlt)
    simpa using this
  obtain ⟨w, hw, hwc⟩ := mem_powLevel.mp
    (unitLevel_le_powLevel_of_residue hqk le_rfl hcq)
  refine ⟨cu / w, by rw [div_pow, hwc, div_self'], ?_⟩
  have hw1 : fieldResidue F (w : F) = 1 := by
    have hsub : fieldResidue F ((w : F) - 1) = 0 :=
      fieldResidue_of_lt_one (hw.2.trans_lt (WithZero.exp_lt_one_iff.mpr (by norm_num)))
    rwa [fieldResidue_sub (by rw [hw.1]) (by rw [map_one]), fieldResidue_one, sub_eq_zero]
      at hsub
  have hwinv : ν ((w : F)⁻¹) ≤ 1 := by rw [map_inv₀, hw.1, inv_one]
  rw [Units.val_div_eq_div_val, Units.val_mk0, div_eq_mul_inv, fieldResidue_mul hc hwinv, hcr]
  have hprod : fieldResidue F (w : F) * fieldResidue F ((w : F)⁻¹) = 1 := by
    rw [← fieldResidue_mul hw.1.le hwinv, mul_inv_cancel₀ w.ne_zero, fieldResidue_one]
  rw [hw1, one_mul] at hprod
  rw [hprod, mul_one]

end Teichmuller

end Langlands.KTheory.MooreSymbol
