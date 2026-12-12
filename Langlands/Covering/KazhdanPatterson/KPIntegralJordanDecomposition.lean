import Langlands.BaseChange.IntegralPrincipalCongruencePowers
import Langlands.Group.GL.IntegralSubgroup
import Langlands.LocalField.CharZeroPadicRealization
import Mathlib.FieldTheory.Finite.Basic

/-! # The finite-order and topologically unipotent parts of an integral matrix -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter ValuativeRel
open scoped _root_.Topology

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- In the topological Jordan decomposition at `p`, the finite-order part `s` has order
prime to `p` and iterating the `p`-th power on `u` converges to the identity. -/
def IsTopologicalJordanDecomposition (p : ℕ) (g s u : G) : Prop :=
  g = s * u ∧ Commute s u ∧ (∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ s ^ m = 1) ∧
    Tendsto (fun j : ℕ => u ^ (p ^ j)) atTop (𝓝 1)

variable [IsTopologicalGroup G] {p : ℕ} {g s u : G}

private theorem pow_totient_mul_eq (hp : 0 < p) {m : ℕ} (hpm : p.Coprime m) (j : ℕ) :
    ∃ k : ℕ, p ^ (m.totient * j) = 1 + m * k :=
  (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ hp)).mp
    (by simpa only [one_pow, pow_mul] using ((Nat.ModEq.pow_totient hpm).pow j).symm)

private theorem tendsto_totient_mul_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun j : ℕ => m.totient * j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j (Nat.totient_pos.mpr hm)) tendsto_id

/-- A sequence of powers of `g` converges to `s`, taking iterates of the `p`-th
power in steps of the totient of a prime-to-`p` exponent of `s`. -/
theorem IsTopologicalJordanDecomposition.tendsto_part (h : IsTopologicalJordanDecomposition p g s u)
    (hp : 0 < p) {m : ℕ} (hm : 0 < m) (hpm : p.Coprime m) (hs : s ^ m = 1) :
    Tendsto (fun j : ℕ => g ^ (p ^ (m.totient * j))) atTop (𝓝 s) := by
  obtain ⟨rfl, hsu, -, hu⟩ := h
  have hspow (j : ℕ) : s ^ (p ^ (m.totient * j)) = s := by
    obtain ⟨k, hk⟩ := pow_totient_mul_eq hp hpm j
    rw [hk, pow_add, pow_one, pow_mul, hs, one_pow, mul_one]
  simpa only [Function.comp_def, hsu.mul_pow, hspow, mul_one] using
    (hu.comp (tendsto_totient_mul_atTop hm)).const_mul s

/-- The two parts are unique. A common prime-to-`p` exponent makes the same
sequence of powers of `g` converge to both finite-order parts. -/
theorem IsTopologicalJordanDecomposition.unique [T2Space G]
    (h : IsTopologicalJordanDecomposition p g s u) (hp : 0 < p) {s' u' : G}
    (h' : IsTopologicalJordanDecomposition p g s' u') : s = s' ∧ u = u' := by
  obtain ⟨a, ha, hpa, hs⟩ := h.2.2.1
  obtain ⟨b, hb, hpb, hs'⟩ := h'.2.2.1
  have hsa : s ^ (a * b) = 1 := by rw [pow_mul, hs, one_pow]
  have hsb : s' ^ (a * b) = 1 := by rw [Nat.mul_comm, pow_mul, hs', one_pow]
  have hab := Nat.mul_pos ha hb
  have hpab := hpa.mul_right hpb
  have he := tendsto_nhds_unique (h.tendsto_part hp hab hpab hsa) (h'.tendsto_part hp hab hpab hsb)
  exact ⟨he, mul_left_cancel (h.1.symm.trans (he.symm ▸ h'.1))⟩

/-- Taking powers preserves the topological Jordan decomposition. -/
theorem IsTopologicalJordanDecomposition.pow (h : IsTopologicalJordanDecomposition p g s u)
    (n : ℕ) : IsTopologicalJordanDecomposition p (g ^ n) (s ^ n) (u ^ n) := by
  obtain ⟨rfl, hsu, ⟨m, hm, hpm, hs⟩, hu⟩ := h
  refine ⟨hsu.mul_pow n, (hsu.pow_pow n n), ⟨m, hm, hpm, ?_⟩, ?_⟩
  · rw [pow_right_comm, hs, one_pow]
  · simpa only [pow_right_comm u n, one_pow] using hu.pow n

/-- A closed subgroup contains `g` exactly when it contains both parts. -/
theorem IsTopologicalJordanDecomposition.mem_subgroup_iff
    (h : IsTopologicalJordanDecomposition p g s u) (hp : 0 < p)
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) :
    g ∈ J ↔ s ∈ J ∧ u ∈ J := by
  refine ⟨fun hg => ?_, fun ⟨hs, hu⟩ => h.1.symm ▸ J.mul_mem hs hu⟩
  obtain ⟨m, hm, hpm, hsm⟩ := h.2.2.1
  have hs : s ∈ J := hJ.mem_of_tendsto
    (h.tendsto_part hp hm hpm hsm) (Eventually.of_forall fun _ => J.pow_mem hg _)
  refine ⟨hs, ?_⟩
  rw [show u = s⁻¹ * g by rw [h.1, inv_mul_cancel_left]]
  exact J.mul_mem (J.inv_mem hs) hg

private theorem exists_decomposition_of_tendsto [T2Space G] (hp : 0 < p)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (hg : g ∈ K)
    (hBasis : ∀ U ∈ 𝓝 (1 : G), ∃ J : OpenSubgroup G, (J : Set G) ⊆ U)
    {m : ℕ} (hm : 0 < m) (hpm : p.Coprime m)
    (hPow : Tendsto (fun j : ℕ => g ^ (m * p ^ j)) atTop (𝓝 1)) :
    ∃ s ∈ K, ∃ u ∈ K, IsTopologicalJordanDecomposition p g s u := by
  let v (j : ℕ) := g ^ (p ^ (m.totient * j))
  have hvK : ∀ᶠ j : ℕ in atTop, v j ∈ K :=
    Eventually.of_forall fun j => K.pow_mem hg (p ^ (m.totient * j))
  obtain ⟨s, hsK, hs⟩ : ∃ s ∈ K, MapClusterPt s atTop v :=
    hK.exists_mapClusterPt (u := v) (le_principal_iff.mpr (mem_map.mpr hvK))
  have hsComm : Commute s g := by
    have hClosed : IsClosed {y : G | y * g = g * y} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    exact hClosed.mem_of_mapClusterPt hs
      (Eventually.of_forall fun _ => (Commute.refl g).pow_left _)
  have hsOrder : s ^ m = 1 := by
    have hsPow : MapClusterPt (s ^ m) atTop (fun j => v j ^ m) :=
      hs.continuousAt_comp (continuous_id.pow m).continuousAt
    have hLimit : Tendsto (fun j => v j ^ m) atTop (𝓝 1) := by
      simpa only [Function.comp_def, v, ← pow_mul, Nat.mul_comm m] using
        hPow.comp (tendsto_totient_mul_atTop hm)
    exact eq_of_nhds_neBot (hsPow.clusterPt.mono hLimit).neBot
  let u := s⁻¹ * g
  have hsu : Commute s u := (Commute.refl s).inv_right.mul_right hsComm
  refine ⟨s, hsK, u, K.mul_mem (K.inv_mem hsK) hg, by simp [u], hsu, ⟨m, hm, hpm, hsOrder⟩, ?_⟩
  rw [tendsto_def]
  intro U hU
  obtain ⟨J, hJU⟩ := hBasis U hU
  filter_upwards [hPow.eventually (J.isOpen.mem_nhds J.one_mem)] with j hj
  have hClosed : IsClosed {y : G | (y ^ (p ^ j))⁻¹ * g ^ (p ^ j) ∈ J} :=
    J.isClosed.preimage (((continuous_id.pow (p ^ j)).inv).mul continuous_const)
  have hSeq (i : ℕ) : (v i ^ (p ^ j))⁻¹ * g ^ (p ^ j) ∈ J := by
    obtain ⟨k, hk⟩ := pow_totient_mul_eq hp hpm i
    have hv : v i ^ (p ^ j) = g ^ (p ^ j) * g ^ (m * p ^ j * k) := by
      dsimp only [v]
      rw [← pow_mul, hk, Nat.add_mul, one_mul, pow_add, Nat.mul_right_comm m k]
    rw [hv, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, pow_mul]
    exact J.inv_mem (J.toSubgroup.pow_mem hj k)
  apply hJU
  change u ^ (p ^ j) ∈ J
  simpa only [Set.mem_ofPred_eq, u, hsComm.inv_left.mul_pow, inv_pow] using
    hClosed.mem_of_mapClusterPt hs (Eventually.of_forall hSeq)

end TopologicalGroup

section LocalField

open Matrix Conductor CharZeroLocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "G" => GeneralLinear (r + 1) F
local notation "I" => IsLocalRing.maximalIdeal O

/-- Iterating the residue characteristic power on the first principal
congruence subgroup converges to the identity. -/
theorem tendsto_residueChar_powers_of_reduction_eq_one
    (g : GeneralLinear (r + 1) O) (hg : GeneralLinearGroup.map (IsLocalRing.residue O) g = 1) :
    Tendsto (fun j : ℕ => GeneralLinearGroup.map (Subring.subtype O) g ^ (residueChar F ^ j))
      atTop (𝓝 1) := by
  let p := residueChar F
  have hp : (p : O) ∈ I := by
    apply (IsLocalRing.residue_eq_zero_iff _).1
    rw [map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hgI : g ∈ integralPrincipalCongruence r I := by
    apply (mem_integralPrincipalCongruence r I g).2
    intro i j
    apply (IsLocalRing.residue_eq_zero_iff _).1
    rw [map_sub]
    have h := congrArg (fun x : GeneralLinear (r + 1) (IsLocalRing.ResidueField O) => x i j) hg
    simpa [GeneralLinearGroup.map_apply, Matrix.one_apply] using sub_eq_zero.mpr h
  have hLevel (k : ℕ) : g ^ (p ^ k) ∈ integralPrincipalCongruence r (I ^ (k + 1)) := by
    induction k with
    | zero => simpa only [Nat.zero_add, pow_zero, pow_one] using hgI
    | succ k ih =>
      rw [pow_succ p, pow_mul]
      exact BaseChange.integralPrincipalCongruence_pow_succ I p hp (k + 1) (Nat.succ_pos _) _ ih
  rw [tendsto_def]
  intro U hU
  obtain ⟨k, -, hKU⟩ := principalLevelCofinal F r U hU
  filter_upwards [eventually_ge_atTop k] with j hj
  apply hKU
  change GeneralLinearGroup.map (Subring.subtype O) g ^ (p ^ j) ∈ principalLevelSubgroup F r k
  rw [← map_pow]
  exact principalLevelSubgroup_antitone F r (hj.trans (Nat.le_succ j))
    ((map_mem_principalCongruenceSubgroup O r _ _).mpr (hLevel j))

/-- An integral invertible matrix has a commuting decomposition into a finite-order part
of order prime to the residue characteristic and a topologically unipotent part. Both
parts are integral. -/
theorem exists_integral_topologicalJordanDecomposition
    (g : G) (hg : g ∈ GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O) :
    ∃ s ∈ GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O,
      ∃ u ∈ GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O,
        IsTopologicalJordanDecomposition (residueChar F) g s u := by
  let K := GeneralLinearGroup.integralSubgroup (Fin (r + 1)) O
  let q := GeneralLinearGroup.map (n := Fin (r + 1)) (IsLocalRing.residue O)
  let p := residueChar F
  have hp := residueChar_prime F
  have hK : IsCompact (K : Set G) := GeneralLinearGroup.isCompact_integralSubgroup _ _
    (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  obtain ⟨a, ha⟩ := (Conductor.mem_integralSubgroup O r g).2
    ((GeneralLinearGroup.mem_integralSubgroup _ _ _).1 hg)
  have hOrder : orderOf (q a) ≠ 0 := (orderOf_pos (q a)).ne'
  obtain ⟨k, m, hpm, hOrderEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hOrder p hp.ne_one
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he => hOrder (by simp [hOrderEq, he]))
  refine exists_decomposition_of_tendsto hp.pos K hK hg (fun U hU => ?_) hm
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm) ?_
  · obtain ⟨k, -, hk⟩ := principalLevelCofinal F r U hU
    exact ⟨principalLevelOpenSubgroup F r k, hk⟩
  · have hRed : q (a ^ (p ^ k * m)) = 1 := by
      rw [map_pow, ← hOrderEq, pow_orderOf_eq_one]
    have hLim := tendsto_residueChar_powers_of_reduction_eq_one _ hRed
    rw [map_pow, ha] at hLim
    apply (tendsto_add_atTop_iff_nat (f := fun j : ℕ => g ^ (m * p ^ j)) k).1
    refine hLim.congr (fun j => ?_)
    change (g ^ (p ^ k * m)) ^ (p ^ j) = g ^ (m * p ^ (j + k))
    rw [← pow_mul, pow_add]
    congr 1
    ac_rfl

end LocalField

end Langlands.KazhdanPatterson
