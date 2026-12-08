import Langlands.BaseChange.CyclicPrincipalSeriesTorusCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weyl eigenvectors with finite-sign normalization

Transporting the identity vector through a simple intertwiner gives joint
torus eigenvectors in permuted parameter order. The finite sign functional
fixes their normalization.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesWeylEigenvectors

open CyclicPrincipalSeriesNormalizedSimple CyclicPrincipalSeriesTorusCoordinates
open Langlands.GeneralLinear

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))

private def permutationSign (w : W) : ℂ := ((Equiv.Perm.sign w : ℤˣ) : ℤ)

private theorem permutationSign_mul_swap (w : W) {i j : Fin (m + 1)} (hij : i ≠ j) :
    permutationSign (w * Equiv.swap i j) = -permutationSign w := by
  simp [permutationSign, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]

/-- The functional transforming by the finite sign character under the right
simple operators. -/
def signEvaluation : (W → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ w, permutationSign w * x w
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

@[simp]
theorem signEvaluation_coordinateVector_one : signEvaluation (coordinateVector (1 : W)) = 1 := by
  change (∑ w : W, permutationSign w * coordinateVector 1 w) = 1
  rw [Finset.sum_eq_single (1 : W)]
  · simp [permutationSign, coordinateVector]
  · intro w _ hw
    simp [coordinateVector, hw]
  · simp

theorem signEvaluation_rightSimple (q : ℂ) {i j : Fin (m + 1)} (hij : i ≠ j) (x : W → ℂ) :
    signEvaluation (rightSimple q i j x) = -signEvaluation x := by
  let s := Equiv.swap i j
  let A (w : W) : ℂ := if w i < w j then q else 1
  let B (w : W) : ℂ := if w i < w j then 0 else q - 1
  have hform (w : W) : rightSimple q i j x w = A w * x (w * s) + B w * x w := by
    rw [rightSimple_apply]
    simp only [A, B, s]
    split_ifs <;> simp only [zero_mul, add_zero, one_mul]
  have hsum : (∑ w : W, permutationSign w * A w * x (w * s)) =
      ∑ w : W, permutationSign (w * s) * A (w * s) * x w := by
    refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun w => ?_
    change _ = permutationSign (w * s * s) * A (w * s * s) * x (w * s)
    rw [mul_assoc w s s, show s * s = 1 from Equiv.swap_mul_self _ _, mul_one]
  change (∑ w : W, permutationSign w * rightSimple q i j x w) =
    -(∑ w : W, permutationSign w * x w)
  simp_rw [hform, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, hsum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show permutationSign (w * s) = -permutationSign w from permutationSign_mul_swap w hij]
  obtain hw | hw := lt_or_gt_of_ne (w.injective.ne hij)
  · have hs : ¬ (w * s) i < (w * s) j := by
      simpa only [s, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        using hw.not_gt
    simp only [A, B, ite_eq_right hs, ite_eq_left hw, mul_one, mul_zero, zero_mul, add_zero, neg_mul]
  · have hs : (w * s) i < (w * s) j := by
      simpa only [s, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hw
    simp only [A, B, ite_eq_left hs, ite_eq_right hw.not_gt]
    ring

theorem signEvaluation_normalizedSimple (q a : ℂ) (ha : 1 - q * a ≠ 0)
    {i j : Fin (m + 1)} (hij : i ≠ j) (x : W → ℂ) :
    signEvaluation (normalizedSimple q a i j x) = -signEvaluation x := by
  simp only [normalizedSimple, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    map_smul, map_add, signEvaluation_rightSimple q hij x, smul_eq_mul]
  rw [show (1 - a) * -signEvaluation x + (q - 1) * a * signEvaluation x =
      (1 - q * a) * -signEvaluation x by ring,
    ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- The denominators needed to construct the eigenvector indexed by `w`.
Only target ratios in inversions of `w` enter. -/
def RegularOnInversions (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (w : W) : Prop :=
  ∀ i j : Fin (m + 1), i < j → w j < w i → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)

/-- A joint torus eigenvector with the sign evaluation of the corresponding
product of normalized simple intertwiners. -/
def IsWeylEigenvector (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (w : W) (x : W → ℂ) : Prop :=
  (∀ r : Fin (m + 1), torusCoordinate b z r x = (z (w⁻¹ r) : ℂ) • x) ∧
    signEvaluation x = (-1 : ℂ) ^ permutationInversionCount (m + 1) w

theorem IsWeylEigenvector.ne_zero {b : ℂˣ} {z : Fin (m + 1) → ℂˣ} {w : W} {x : W → ℂ}
    (h : IsWeylEigenvector b z w x) : x ≠ 0 := by
  intro hx
  have hs := h.2
  rw [hx, map_zero] at hs
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hs.symm

private theorem swap_lt_swap_of_ne {i j k l : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hkl : k < l) (hpair : ¬ (k = i ∧ l = j)) :
    Equiv.swap i j k < Equiv.swap i j l := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

/-- A normalized joint eigenvector exists for each permutation with regular
denominators on its inversions. -/
theorem exists_weylEigenvector (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (w : W)
    (hreg : RegularOnInversions b z w) :
    ∃ x : W → ℂ, IsWeylEigenvector b z w x := by
  induction w using (measure (permutationInversionCount (m + 1))).wf.induction generalizing z with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      refine ⟨coordinateVector 1, ?_, ?_⟩
      · intro r
        simpa only [inv_one, Equiv.Perm.one_apply] using torusCoordinate_coordinateVector_one b z r
      · rw [permutationInversionCount_one, pow_zero, signEvaluation_coordinateVector_one]
    obtain ⟨k, hk, hdesc⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one hw
    let i : Fin (m + 1) := ⟨k, by omega⟩
    let j : Fin (m + 1) := ⟨k + 1, hk⟩
    let s := Equiv.swap i j
    let v := w * s
    let z' := z ∘ s
    let q := (b : ℂ) ^ 2
    let a : ℂ := (z j / z i : ℂˣ)
    let R := normalizedSimple q a i j
    have hij : j.val = i.val + 1 := rfl
    have hlt : i < j := by omega
    have hdes : w j < w i := hdesc
    have hvlength : permutationInversionCount (m + 1) v + 1 =
        permutationInversionCount (m + 1) w :=
      permutationInversionCount_mul_simpleReflection hij.symm hdes
    have hvlt : permutationInversionCount (m + 1) v < permutationInversionCount (m + 1) w := by
      omega
    have hden : 1 - q * a ≠ 0 := by
      intro he
      apply hreg i j hlt hdes
      change (z i : ℂ) = q * (z j : ℂ)
      calc
        _ = 1 * (z i : ℂ) := (one_mul _).symm
        _ = _ := by
          rw [sub_eq_zero.mp he, mul_assoc]
          change q * (((z j / z i : ℂˣ) : ℂ) * (z i : ℂ)) = _
          rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ (z i).ne_zero]
    have hreg' : RegularOnInversions b z' v := by
      intro r t hrt hvt
      have hpair : ¬ (r = i ∧ t = j) := by
        rintro ⟨rfl, rfl⟩
        exact hdes.not_gt (by
          simpa only [v, s, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            using hvt)
      have hst : s r < s t := swap_lt_swap_of_ne hij hrt hpair
      exact hreg (s r) (s t) hst hvt
    obtain ⟨y, hy, hsign⟩ := ih v hvlt z' hreg'
    have hswap : z' ∘ s = z := by
      funext r
      simp only [z', s, Function.comp_apply, Equiv.swap_apply_self]
    have ha : ((z' i / z' j : ℂˣ) : ℂ) = a := by
      simp only [a, z', s, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    refine ⟨R y, ?_, ?_⟩
    · intro r
      have hc := torusCoordinate_mul_normalizedSimple b z' hij r
      change torusCoordinate b (z' ∘ s) r *
          normalizedSimple q ((z' i / z' j : ℂˣ) : ℂ) i j =
        normalizedSimple q ((z' i / z' j : ℂˣ) : ℂ) i j * torusCoordinate b z' r at hc
      rw [hswap, ha] at hc
      have hr := LinearMap.congr_fun hc y
      simp only [Module.End.mul_apply] at hr
      change torusCoordinate b z r (R y) = (z (w⁻¹ r) : ℂ) • R y
      rw [hr, hy r, map_smul]
      have hperm : z' (v⁻¹ r) = z (w⁻¹ r) := by
        simp only [z', v, s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
          Equiv.swap_apply_self, Function.comp_apply]
      rw [hperm]
    · rw [signEvaluation_normalizedSimple q a hden hlt.ne y, hsign, ← hvlength, pow_succ]
      ring

private theorem exists_distinct_eigenvalue {z : Fin (m + 1) → ℂˣ} (hz : Function.Injective z)
    {v w : W} (hvw : v ≠ w) :
    ∃ r : Fin (m + 1), (z (v⁻¹ r) : ℂ) ≠ (z (w⁻¹ r) : ℂ) := by
  by_contra! h
  apply hvw
  apply inv_injective
  exact Equiv.ext fun r => hz (Units.ext (h r))

private theorem torusCoordinate_sub_sum (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (x : W → (W → ℂ)) (hx : ∀ w, IsWeylEigenvector b z w (x w))
    (r : Fin (m + 1)) (d : ℂ) (s : Finset W) (c : W → ℂ) :
    (torusCoordinate b z r - d • 1) (∑ u ∈ s, c u • x u) =
      ∑ u ∈ s, (c u * ((z (u⁻¹ r) : ℂ) - d)) • x u := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul]
  change c u • (torusCoordinate b z r (x u) - d • x u) = _
  rw [(hx u).1 r, ← sub_smul, smul_smul]

/-- Distinct inducing parameters give linearly independent joint eigenvectors
indexed by distinct Weyl elements. -/
theorem linearIndependent_weylEigenvectors (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (hz : Function.Injective z) (x : W → (W → ℂ)) (hx : ∀ w, IsWeylEigenvector b z w (x w)) :
    LinearIndependent ℂ x := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hc w hw
    by_cases h : ∃ v ∈ s, v ≠ w
    · obtain ⟨v, hv, hvw⟩ := h
      obtain ⟨r, hr⟩ := exists_distinct_eigenvalue hz hvw.symm
      let a (u : W) := c u * ((z (u⁻¹ r) : ℂ) - (z (v⁻¹ r) : ℂ))
      have hsum := torusCoordinate_sub_sum b z x hx r (z (v⁻¹ r) : ℂ) s c
      rw [hc, map_zero] at hsum
      change 0 = ∑ u ∈ s, a u • x u at hsum
      have hs := Finset.sum_erase_add s (fun u => a u • x u) hv
      have ha : a v • x v = 0 := by simp [a]
      rw [ha, add_zero, ← hsum] at hs
      have hzero := ih (s.erase v) (Finset.erase_ssubset hv) a hs w
        (Finset.mem_erase.mpr ⟨hvw.symm, hw⟩)
      exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hr)
    · rw [Finset.sum_eq_single w] at hc
      · exact (smul_eq_zero_iff_left (hx w).ne_zero).mp hc
      · intro v hv hvw
        exact (h ⟨v, hv, hvw⟩).elim
      · exact fun hn => (hn hw).elim

private def chosenEigenvector (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)) (w : W) :
    W → ℂ :=
  (exists_weylEigenvector b z w (fun i j hij _ => hreg i j hij)).choose

private theorem chosenEigenvector_spec (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)) (w : W) :
    IsWeylEigenvector b z w (chosenEigenvector b z hreg w) :=
  (exists_weylEigenvector b z w (fun i j hij _ => hreg i j hij)).choose_spec

/-- The sign-normalized joint eigenbasis when the target parameters are
pairwise distinct and its ordered simple denominators are nonzero. -/
def weylEigenbasis (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)) :
    Module.Basis W ℂ (W → ℂ) := by
  classical
  exact basisOfPiSpaceOfLinearIndependent
    (linearIndependent_weylEigenvectors b z hz _ (chosenEigenvector_spec b z hreg))

theorem weylEigenbasis_spec (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)) (w : W) :
    IsWeylEigenvector b z w (weylEigenbasis b z hz hreg w) := by
  classical
  unfold weylEigenbasis
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  exact chosenEigenvector_spec b z hreg w

/-- An eigenvector with the prescribed sign evaluation equals the
corresponding basis vector. -/
theorem eq_weylEigenbasis_of_isWeylEigenvector (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    {w : W} {y : W → ℂ} (hy : IsWeylEigenvector b z w y) :
    y = weylEigenbasis b z hz hreg w := by
  classical
  let e := weylEigenbasis b z hz hreg
  let c (v : W) := e.repr y v
  have he (v : W) := weylEigenbasis_spec b z hz hreg v
  have hzero (v : W) (hv : v ≠ w) : c v = 0 := by
    obtain ⟨r, hr⟩ := exists_distinct_eigenvalue hz hv
    have hsum := torusCoordinate_sub_sum b z e he r (z (w⁻¹ r) : ℂ) Finset.univ c
    change (torusCoordinate b z r - (z (w⁻¹ r) : ℂ) • 1)
      (∑ u, e.repr y u • e u) = _ at hsum
    rw [e.sum_repr, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      hy.1 r, sub_self] at hsum
    have h := (Fintype.linearIndependent_iff.mp e.linearIndependent _ hsum.symm) v
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hr)
  have hy' : y = c w • e w := by
    calc
      _ = ∑ v, c v • e v := (e.sum_repr y).symm
      _ = _ := by
        rw [Finset.sum_eq_single w]
        · intro v _ hv
          rw [hzero v hv, zero_smul]
        · simp
  have hs : c w = 1 := by
    have h := congrArg (signEvaluation (m := m)) hy'
    rw [map_smul, hy.2, (he w).2, smul_eq_mul] at h
    exact mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (by simpa only [one_mul] using h.symm)
  rw [hy', hs, one_smul]

end Langlands.BaseChange.CyclicPrincipalSeriesWeylEigenvectors

namespace Langlands.BaseChange

open CyclicPrincipalSeriesWeylEigenvectors

/-- At distinct regular parameters the coordinate module has a Weyl basis
with permuted joint eigenvalues and prescribed sign evaluation. -/
def CyclicPrincipalSeriesWeylEigenvectorsStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ), Function.Injective z →
    (∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)) →
    let W := Equiv.Perm (Fin (m + 1))
    ∃ e : Module.Basis W ℂ (W → ℂ),
      ∀ w : W, IsWeylEigenvector b z w (e w) ∧
        ∀ x, IsWeylEigenvector b z w x → x = e w

theorem cyclicPrincipalSeriesWeylEigenvectors : CyclicPrincipalSeriesWeylEigenvectorsStatement := by
  intro m b z hz hreg
  exact ⟨weylEigenbasis b z hz hreg, fun w =>
    ⟨weylEigenbasis_spec b z hz hreg w, fun _ =>
      eq_weylEigenbasis_of_isWeylEigenvector b z hz hreg⟩⟩

end Langlands.BaseChange
