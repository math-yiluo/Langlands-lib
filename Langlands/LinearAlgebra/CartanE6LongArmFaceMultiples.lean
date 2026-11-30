import Langlands.LinearAlgebra.CartanE6ComplementaryTypeA2

/-! # Long-arm face pairings of E₆ roots -/

noncomputable section

open scoped BigOperators

namespace Langlands.CartanE6Root

open RootReflectionCoefficients

/-- The signed coefficient list of the `72` roots of type `E₆`: index `0` keeps the sign of
the positive root, index `1` negates it. -/
private def signedCoefficients (s : Fin 2) (i : Fin 36) : Fin 6 → ℤ :=
  if s = 0 then positiveCoefficients i else -positiveCoefficients i

/-- The integer pairing of a coefficient vector with the simple coroot at a vertex,
computed from the Cartan matrix of `E₆`. -/
private def coefficientPairing (c : Fin 6 → ℤ) (j : Fin 6) : ℤ :=
  ∑ k, c k * CartanMatrix.E 6 k j

/-- The indices of the six positive roots with zero coefficients at the vertices `1` and `3`. -/
private def longArmFaceIndices : Finset (Fin 36) := {0, 2, 4, 5, 6, 10}

private theorem faceIndex_of_coefficients :
    ∀ (s : Fin 2) (i : Fin 36), signedCoefficients s i 1 + signedCoefficients s i 3 = 0 →
      i ∈ longArmFaceIndices := by
  decide

private theorem coefficientPairing_bound :
    ∀ (s : Fin 2) (i : Fin 36) (j : Fin 6),
      -2 ≤ coefficientPairing (signedCoefficients s i) j ∧
        coefficientPairing (signedCoefficients s i) j ≤ 2 := by
  decide

private theorem longArm_not_mem :
    ∀ j ∈ ({0, 2, 4, 5} : Finset (Fin 6)), j ∉ shortArmAndCenter := by
  decide

private theorem face_pairing_ne_zero :
    ∀ (s : Fin 2), ∀ i ∈ longArmFaceIndices,
      ∃ j ∈ ({0, 2, 4, 5} : Finset (Fin 6)), coefficientPairing (signedCoefficients s i) j ≠ 0 := by
  decide

set_option maxHeartbeats 4000000 in
private theorem face_multiple_check :
    ∀ (s : Fin 2) (i : Fin 36) (s₁ : Fin 2), ∀ i₁ ∈ longArmFaceIndices, ∀ n : Fin 3, n ≠ 0 →
      (∀ j ∈ ({0, 2, 4, 5} : Finset (Fin 6)),
        coefficientPairing (signedCoefficients s i) j =
          (n.val : ℤ) * coefficientPairing (signedCoefficients s₁ i₁) j) →
      signedCoefficients s i 1 = 0 ∧ signedCoefficients s i 3 = 0 := by
  decide

variable {J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (P : RootDatum J X Y) (a : Fin 6 → J)

private theorem combination_neg' (c : Fin 6 → ℤ) :
    combination P a (-c) = -combination P a c := by
  simp only [combination, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

private theorem combination_apply (c : Fin 6 → ℤ) (y : Y) (w : Fin 6 → ℤ)
    (hw : ∀ k, P.toLinearMap (P.root (a k)) y = w k) :
    P.toLinearMap (combination P a c) y = ∑ k, c k * w k := by
  simp only [combination, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, hw,
    smul_eq_mul]

private theorem combination_pairing
    (hM : ∀ i j, P.pairing (a i) (a j) = CartanMatrix.E 6 i j) (c : Fin 6 → ℤ) (j : Fin 6) :
    P.toLinearMap (combination P a c) (P.coroot (a j)) = coefficientPairing c j :=
  combination_apply P a c _ _ fun k => by
    rw [RootPairing.root_coroot_eq_pairing, hM]

private theorem exists_signed (P : RootDatum J X Y) [Finite J] [P.IsReduced] (b : P.Base)
    (e : b.support ≃ Fin 6)
    (hM : ∀ i j, P.pairing (e.symm i).val (e.symm j).val = CartanMatrix.E 6 i j) (r : J) :
    ∃ (s : Fin 2) (i : Fin 36),
      P.root r = combination P (fun j => (e.symm j).val) (signedCoefficients s i) := by
  obtain ⟨i, h | h⟩ := exists_signedCoefficients P b e hM r
  · exact ⟨0, i, by simpa [signedCoefficients] using h⟩
  · refine ⟨1, i, ?_⟩
    rw [h, signedCoefficients]
    simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, combination_neg']

private theorem root'_eq_sum (P : RootDatum J X Y) (a : Fin 6 → J) (r : J) (s : Fin 2)
    (i : Fin 36) (h : P.root r = combination P a (signedCoefficients s i)) (y : Y)
    (w : Fin 6 → ℤ) (hw : ∀ k, P.toLinearMap (P.root (a k)) y = w k) :
    P.root' r y = ∑ k, signedCoefficients s i k * w k := by
  change P.toLinearMap (P.root r) y = _
  rw [h, combination_apply P a _ y w hw]

private theorem pairing_eq_coefficientPairing (P : RootDatum J X Y) (a : Fin 6 → J)
    (hM : ∀ i j, P.pairing (a i) (a j) = CartanMatrix.E 6 i j) (r : J) (s : Fin 2)
    (i : Fin 36) (h : P.root r = combination P a (signedCoefficients s i)) (j : Fin 6) :
    P.pairing r (a j) = coefficientPairing (signedCoefficients s i) j := by
  rw [← RootPairing.root_coroot_eq_pairing]
  change P.toLinearMap (P.root r) (P.coroot (a j)) = _
  rw [h, combination_pairing P a hM]

/-- The pairing of `ν` with a root expanded in simple roots: `m` times the sum of the
coefficients at the vertices `1` and `3`. -/
private theorem root'_nu_eq (P : RootDatum J X Y) (a : Fin 6 → J) (ν : Y) (m : ℤ)
    (hν : ∀ k : Fin 6, P.toLinearMap (P.root (a k)) ν = if k ∈ shortArmAndCenter then m else 0)
    (r : J) (s : Fin 2) (i : Fin 36) (h : P.root r = combination P a (signedCoefficients s i)) :
    P.root' r ν = m * (signedCoefficients s i 1 + signedCoefficients s i 3) := by
  rw [root'_eq_sum P a r s i h ν _ hν, Fin.sum_univ_six]
  simp only [shortArmAndCenter]
  simp
  ring

variable [Finite J] [P.IsReduced] (b : P.Base) (e : b.support ≃ Fin 6)
  (hM : ∀ i j, P.pairing (e.symm i).val (e.symm j).val = CartanMatrix.E 6 i j)
  (ν : Y) (m : ℤ) (hm : 0 < m)
  (hν : ∀ k : Fin 6, P.root' (e.symm k).val ν = if k ∈ shortArmAndCenter then m else 0)

include hM hm hν

/-- A root of `E₆` on which `ν` vanishes pairs nontrivially with one of the simple coroots of
the two long-arm chains `{0, 2}` and `{4, 5}`. Here `ν` pairs to `m > 0` with the simple roots
at the vertices `1` and `3` and to zero with the others, so the roots on which it vanishes form
the root subsystem of type `A₂ × A₂` spanned by the four long-arm simple roots. -/
theorem exists_longArm_pairing_ne_zero (r : J) (hr : P.root' r ν = 0) :
    ∃ k : Fin 6, k ∉ shortArmAndCenter ∧ P.pairing r (e.symm k).val ≠ 0 := by
  classical
  let a : Fin 6 → J := fun j => (e.symm j).val
  obtain ⟨s, i, h⟩ := exists_signed P b e hM r
  have hsum : signedCoefficients s i 1 + signedCoefficients s i 3 = 0 := by
    have h' := root'_nu_eq P a ν m hν r s i h
    rw [hr] at h'
    rcases mul_eq_zero.mp h'.symm with h | h
    · exact absurd h hm.ne'
    · exact h
  obtain ⟨k, hk, hne⟩ := face_pairing_ne_zero s i (faceIndex_of_coefficients s i hsum)
  refine ⟨k, longArm_not_mem k hk, ?_⟩
  rw [pairing_eq_coefficientPairing P a hM r s i h k]
  exact hne

/-- Let `ν` pair to `m > 0` with the simple roots of `E₆` at the vertices `1` and `3` and to
zero with the others. If `ν` vanishes on a root `r₁`, and the pairings of a root `r` with the
four simple coroots of the two long-arm chains `{0, 2}` and `{4, 5}` are `n > 0` times those
of `r₁`, then `ν` vanishes on `r`. -/
theorem root'_eq_zero_of_longArm_pairing_multiple (r r₁ : J) (hr₁ : P.root' r₁ ν = 0)
    (n : ℤ) (hn : 0 < n)
    (hface : ∀ k : Fin 6, k ∉ shortArmAndCenter →
      P.pairing r (e.symm k).val = n * P.pairing r₁ (e.symm k).val) :
    P.root' r ν = 0 := by
  classical
  let a : Fin 6 → J := fun j => (e.symm j).val
  obtain ⟨s, i, hr⟩ := exists_signed P b e hM r
  obtain ⟨s₁, i₁, hr₁'⟩ := exists_signed P b e hM r₁
  have hM' : ∀ i j, P.pairing (a i) (a j) = CartanMatrix.E 6 i j := hM
  have hsum : signedCoefficients s₁ i₁ 1 + signedCoefficients s₁ i₁ 3 = 0 := by
    have h' := root'_nu_eq P a ν m hν r₁ s₁ i₁ hr₁'
    rw [hr₁] at h'
    rcases mul_eq_zero.mp h'.symm with h | h
    · exact absurd h hm.ne'
    · exact h
  have hi₁ := faceIndex_of_coefficients s₁ i₁ hsum
  -- the multiple is at most two
  obtain ⟨j₀, hj₀, hne⟩ := face_pairing_ne_zero s₁ i₁ hi₁
  have hmul := hface j₀ (longArm_not_mem j₀ hj₀)
  rw [pairing_eq_coefficientPairing P a hM' r s i hr,
    pairing_eq_coefficientPairing P a hM' r₁ s₁ i₁ hr₁'] at hmul
  have hb := coefficientPairing_bound s i j₀
  have hn2 : n ≤ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · nlinarith
    · nlinarith
  obtain ⟨n', hn'⟩ : ∃ n' : Fin 3, (n'.val : ℤ) = n :=
    ⟨⟨n.toNat, by omega⟩, by simp; omega⟩
  have hn'0 : n' ≠ 0 := by
    rintro rfl
    simp at hn'
    omega
  have hcoeff := face_multiple_check s i s₁ i₁ hi₁ n' hn'0 (by
    intro j hj
    have h := hface j (longArm_not_mem j hj)
    rw [pairing_eq_coefficientPairing P a hM' r s i hr,
      pairing_eq_coefficientPairing P a hM' r₁ s₁ i₁ hr₁'] at h
    rw [hn']
    exact h)
  rw [root'_nu_eq P a ν m hν r s i hr, hcoeff.1, hcoeff.2]
  simp

/-- Let `ν` pair to `m > 0` with the simple roots of `E₆` at the vertices `1` and `3` and to
zero with the others. Let `ν` vanish on the root `r₁`, and let the root `r₂` pair to zero with
the four simple coroots of the long-arm chains `{0, 2}` and `{4, 5}`. Then no combination
`n r₁ + n' r₂` with `n, n' > 0` is zero or a root. -/
theorem nsmul_add_nsmul_ne_zero_not_root (r₁ r₂ : J) (hr₁ : P.root' r₁ ν = 0)
    (hr₂ : ∀ k : Fin 6, k ∉ shortArmAndCenter → P.pairing r₂ (e.symm k).val = 0)
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n') :
    n • P.root r₁ + n' • P.root r₂ ≠ 0 ∧
      n • P.root r₁ + n' • P.root r₂ ∉ Set.range P.root := by
  have hcomb (k : Fin 6) (hk : k ∉ shortArmAndCenter) :
      P.toLinearMap (n • P.root r₁ + n' • P.root r₂) (P.coroot (e.symm k).val) =
        (n : ℤ) * P.pairing r₁ (e.symm k).val := by
    simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply,
      RootPairing.root_coroot_eq_pairing, hr₂ k hk, smul_zero, add_zero, nsmul_eq_mul]
  obtain ⟨k, hk, hne⟩ := exists_longArm_pairing_ne_zero P b e hM ν m hm hν r₁ hr₁
  constructor
  · intro h0
    have h := hcomb k hk
    rw [h0, map_zero, LinearMap.zero_apply] at h
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact hne ((mul_eq_zero.mp h.symm).resolve_left hn0)
  · rintro ⟨r, hr⟩
    have hface : ∀ k : Fin 6, k ∉ shortArmAndCenter →
        P.pairing r (e.symm k).val = (n : ℤ) * P.pairing r₁ (e.symm k).val := by
      intro k hk
      rw [← RootPairing.root_coroot_eq_pairing, hr, hcomb k hk]
    have hr0 := root'_eq_zero_of_longArm_pairing_multiple P b e hM ν m hm hν r r₁ hr₁ n
      (by exact_mod_cast hn) hface
    -- `ν` then vanishes on `r₂`, so `r₂` pairs nontrivially with a long-arm coroot
    have hν₂ : P.root' r₂ ν = 0 := by
      have h : P.toLinearMap (n • P.root r₁ + n' • P.root r₂) ν = 0 := by
        rw [← hr]
        exact hr0
      change P.toLinearMap (P.root r₁) ν = 0 at hr₁
      simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, hr₁,
        smul_zero, zero_add] at h
      change n' • P.toLinearMap (P.root r₂) ν = 0 at h
      rw [nsmul_eq_mul] at h
      have hn0 : (n' : ℤ) ≠ 0 := by exact_mod_cast hn'.ne'
      exact (mul_eq_zero.mp h).resolve_left hn0
    obtain ⟨k₂, hk₂, hne₂⟩ := exists_longArm_pairing_ne_zero P b e hM ν m hm hν r₂ hν₂
    exact hne₂ (hr₂ k₂ hk₂)

end Langlands.CartanE6Root
