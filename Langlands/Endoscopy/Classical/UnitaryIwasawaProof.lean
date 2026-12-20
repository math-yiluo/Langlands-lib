import Langlands.Endoscopy.Classical.UnitaryIwasawaStatement
import Langlands.Endoscopy.Classical.IsotropicFlagReduction
import Langlands.LinearAlgebra.EpsilonHermitian.Chord
import Langlands.Group.Unitary.EpsilonForm
import Langlands.LocalFactor.Ramification.Galois

/-! # Iwasawa decomposition for the standard p-adic unitary Jacquet cells

The stabilizer of the standard lattice is a compact open subgroup of the signed
unitary group which, together with every standard parabolic, gives the Iwasawa
decomposition. Columns are reduced one at a time by integral isometries of the
form `IsotropicFlagCoordinates.ReducesLines` asks for: an isotropic vector is
normalized at a hyperbolic coordinate of largest valuation and carried to the
next axis by at most three chord isometries.
-/

noncomputable section

namespace Langlands.Endoscopy.QuasiSplitUnitary

open _root_.Matrix GeneralLinear SelfDualBlocks Shimura.KottwitzDual
open SplitBC (Family size Index cutLabel cutLabel_monotone two_mul_le_size)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v

section SignedForm

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) {d : ℕ}

include hσ in
theorem involutive_of_mul_self : Function.Involutive σ.toAlgHom := fun x => by
  change (σ * σ) x = x
  rw [hσ]
  rfl

variable (d) in
/-- The sign `(-1)^(d-1)` of the signed antidiagonal form of size `d`. -/
def formSign : ℤˣ := (-1) ^ (d - 1)

omit [Field K] [Algebra K L] in
theorem formSign_cast : ((formSign d : ℤ) : L) = (-1) ^ (d - 1) := by
  simp [formSign]

omit [Field K] [Algebra K L] in
theorem neg_one_pow_rev (j : Fin d) :
    ((-1 : L) ^ (j : ℕ)) = ((formSign d : ℤ) : L) * (-1) ^ (j.rev : ℕ) := by
  have h : (d - 1) + (j.rev : ℕ) = (j : ℕ) + 2 * (j.rev : ℕ) := by
    rw [Fin.val_rev]; omega
  rw [formSign_cast, ← pow_add, h, pow_add, pow_mul]
  simp

theorem signedAntidiagonal_conj (i j : Fin d) :
    signedAntidiagonal d L j i =
      ((formSign d : ℤ) : L) * σ.toAlgHom (signedAntidiagonal d L i j) := by
  simp only [signedAntidiagonal]
  by_cases h : i = j.rev
  · subst h
    simp only [Fin.rev_rev, ite_true, map_pow, map_neg, map_one]
    exact neg_one_pow_rev j
  · have h' : j ≠ i.rev := fun e => h (by rw [e, Fin.rev_rev])
    simp [h, h']

/-- The column form `x ⬝ᵥ J σ(y)` of the signed antidiagonal `J`, linear in
the first variable. -/
def signedForm :
    EpsilonHermitianForm (UnitaryGroup.ringInvo σ.toAlgHom (involutive_of_mul_self σ hσ))
      (formSign d) (Fin d → L) :=
  UnitaryGroup.epsilonFormOf σ.toAlgHom (involutive_of_mul_self σ hσ) (formSign d)
    (signedAntidiagonal d L) (signedAntidiagonal_conj σ)

theorem signedForm_single_left (a : Fin d) (x : Fin d → L) :
    signedForm σ hσ (Pi.single a 1) x = (-1) ^ (a : ℕ) * σ (x a.rev) := by
  rw [signedForm, UnitaryGroup.epsilonFormOf_single_left]
  simp only [mulVec, dotProduct, signedAntidiagonal]
  rw [Finset.sum_eq_single a.rev]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem signedForm_single_right (x : Fin d → L) (a : Fin d) :
    signedForm σ hσ x (Pi.single a 1) = x a.rev * (-1) ^ (a.rev : ℕ) := by
  rw [signedForm, UnitaryGroup.epsilonFormOf_single_right]
  simp only [dotProduct, Matrix.col_apply, signedAntidiagonal]
  rw [Finset.sum_eq_single a.rev]
  · simp
  · intro k _ hk
    have : a ≠ k.rev := fun e => hk (by rw [e, Fin.rev_rev])
    simp [this]
  · simp

theorem signedForm_apply (x y : Fin d → L) :
    signedForm σ hσ x y = ∑ k, x k * ((-1) ^ (k : ℕ) * σ (y k.rev)) := by
  rw [signedForm, UnitaryGroup.epsilonFormOf_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← signedForm_single_left σ hσ, signedForm, UnitaryGroup.epsilonFormOf_single_left]

/-- The unitary group of the signed antidiagonal is the isometry group of `signedForm`. -/
theorem mem_groupOf_iff_signedForm (g : GeneralLinear d L) :
    g ∈ groupOf σ d ↔
      ∀ x y, signedForm σ hσ (g.val *ᵥ x) (g.val *ᵥ y) = signedForm σ hσ x y :=
  UnitaryGroup.mem_ofForm_iff_epsilonFormOf (involutive_of_mul_self σ hσ)
    (signedAntidiagonal_conj σ) g

end SignedForm

section Chord

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) {d : ℕ} (O : Subring L)

/-- `x` is carried to `y` by a unitary matrix with entries of it and of its
inverse in `O`, which preserves the flag of the first `i` coordinate axes. -/
def IntegrallyCarries (i : ℕ) (x y : Fin d → L) : Prop :=
  ∃ g : GeneralLinear d L, g ∈ groupOf σ d ∧
    g ∈ GeneralLinearGroup.integralSubgroup (Fin d) O ∧ g ∈ initialFlag L d i ∧ g.val *ᵥ x = y

variable {σ O}

theorem IntegrallyCarries.refl (i : ℕ) (x : Fin d → L) : IntegrallyCarries σ O i x x :=
  ⟨1, one_mem _, one_mem _, one_mem _, by simp⟩

theorem IntegrallyCarries.trans {i : ℕ} {x y z : Fin d → L} (h₁ : IntegrallyCarries σ O i x y)
    (h₂ : IntegrallyCarries σ O i y z) : IntegrallyCarries σ O i x z := by
  obtain ⟨g, hg, hk, hf, hx⟩ := h₁
  obtain ⟨g', hg', hk', hf', hy⟩ := h₂
  refine ⟨g' * g, mul_mem hg' hg, mul_mem hk' hk, mul_mem hf' hf, ?_⟩
  rw [Units.val_mul, ← mulVec_mulVec, hx, hy]

theorem sign_mul {a b : L} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem sign_mem {a : L} (ha : a = 1 ∨ a = -1) : a ∈ O := by
  rcases ha with rfl | rfl
  · exact O.one_mem
  · exact O.neg_mem O.one_mem

variable (σ)

/-- The entries of a chord matrix between integral vectors are integral when the
inverse of the pairing in its denominator is. -/
theorem chordMatrix_entry_mem (hO : ∀ x ∈ O, σ x ∈ O) {u t : Fin d → L}
    (hu : ∀ j, u j ∈ O) (ht : ∀ j, t j ∈ O)
    (he : signedForm σ hσ u u = signedForm σ hσ t t) (hp : signedForm σ hσ u (u - t) ≠ 0)
    (hinv : (signedForm σ hσ u (u - t))⁻¹ ∈ O) (l j : Fin d) :
    (EpsilonHermitianForm.chordMatrix he hp).val l j ∈ O := by
  have h := congrFun (EpsilonHermitianForm.chordMatrix_mulVec he hp (Pi.single j 1)) l
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [h, EpsilonHermitianForm.chord_apply, signedForm_single_left]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine O.sub_mem ?_ (O.mul_mem (O.mul_mem (O.mul_mem ?_ (hO _ (O.sub_mem (hu _) (ht _))))
    hinv) (O.sub_mem (hu l) (ht l)))
  · by_cases hlj : l = j
    · subst hlj
      simp [O.one_mem]
    · simp [hlj, O.zero_mem]
  · exact O.pow_mem (O.neg_mem O.one_mem) _

/-- Two integral isotropic vectors with pairing `±1` and vanishing reversed
coordinates below `i` are related by an integral chord isometry. -/
theorem integrallyCarries_of_pairing (hO : ∀ x ∈ O, σ x ∈ O) {i : ℕ} {x y : Fin d → L}
    (hx : ∀ j, x j ∈ O) (hy : ∀ j, y j ∈ O) (hxx : signedForm σ hσ x x = 0)
    (hyy : signedForm σ hσ y y = 0)
    (hxy : signedForm σ hσ x y = 1 ∨ signedForm σ hσ x y = -1)
    (hxo : ∀ j : Fin d, j.val < i → x j.rev = 0) (hyo : ∀ j : Fin d, j.val < i → y j.rev = 0) :
    IntegrallyCarries σ O i x y := by
  set B := signedForm σ hσ (d := d) with hB
  have he : B x x = B y y := hxx.trans hyy.symm
  have hyx : B y x = 1 ∨ B y x = -1 := by
    rw [B.conj_swap, UnitaryGroup.conj_ringInvo, formSign_cast]
    refine sign_mul (neg_one_pow_eq_or L _) ?_
    rcases hxy with h | h <;> rw [h] <;> simp
  have hxy' : B x (x - y) = -B x y := by rw [B.map_sub_right, hxx, zero_sub]
  have hyx' : B y (y - x) = -B y x := by rw [B.map_sub_right, hyy, zero_sub]
  have hp : B x (x - y) ≠ 0 := by
    rw [hxy']
    rcases hxy with h | h <;> simp [h]
  have hneg {a : L} (ha : a = 1 ∨ a = -1) : (-a)⁻¹ ∈ O := by
    apply sign_mem
    rcases ha with rfl | rfl <;> simp
  refine ⟨EpsilonHermitianForm.chordMatrix he hp, ?_, ?_, ?_, ?_⟩
  · refine (mem_groupOf_iff_signedForm σ hσ _).mpr fun a b => ?_
    rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chordMatrix_mulVec]
    exact EpsilonHermitianForm.chordMap_pair he hp a b
  · refine (GeneralLinearGroup.mem_integralSubgroup (Fin d) O _).mpr ⟨fun l j => ?_, fun l j => ?_⟩
    · exact chordMatrix_entry_mem σ hσ hO hx hy he hp (by rw [hxy']; exact hneg hxy) l j
    · rw [EpsilonHermitianForm.chordMatrix_inv]
      exact chordMatrix_entry_mem σ hσ hO hy hx he.symm _ (by rw [hyx']; exact hneg hyx) l j
  · refine mem_initialFlag_iff.mpr fun l j hj hjl => ?_
    have hfix : EpsilonHermitianForm.chord he hp (Pi.single j 1) = Pi.single j 1 := by
      apply EpsilonHermitianForm.chord_fixed
      rw [signedForm_single_left, Pi.sub_apply, hxo j hj, hyo j hj, sub_zero, map_zero, mul_zero]
    have h := congrFun (EpsilonHermitianForm.chordMatrix_mulVec he hp (Pi.single j 1)) l
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hfix] at h
    rw [h, Pi.single_eq_of_ne (ne_of_gt hjl)]
  · rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chord_source]

end Chord

section Axes

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) {d : ℕ} {O : Subring L}

theorem single_mem (a j : Fin d) : (Pi.single a (1 : L) : Fin d → L) j ∈ O := by
  by_cases h : j = a
  · subst h
    simp [O.one_mem]
  · simp [h, O.zero_mem]

theorem single_rev_eq_zero {i : ℕ} {a : Fin d} (ha : i ≤ a.rev.val) (j : Fin d)
    (hj : j.val < i) : (Pi.single a (1 : L) : Fin d → L) j.rev = 0 := by
  apply Pi.single_eq_of_ne
  rintro rfl
  rw [Fin.rev_rev] at ha
  omega

theorem signedForm_single_single (a b : Fin d) :
    signedForm σ hσ (Pi.single a 1) (Pi.single b 1) =
      if a.rev = b then (-1) ^ (a : ℕ) else 0 := by
  rw [signedForm_single_left]
  by_cases h : a.rev = b
  · subst h
    simp
  · simp [h]

include hσ in
/-- Two noncentral axes outside the first and last `i` coordinates are related
by at most two integral chords. -/
theorem integrallyCarries_single (hO : ∀ x ∈ O, σ x ∈ O) {i : ℕ} {c t : Fin d}
    (hc : c.rev ≠ c) (ht : t.rev ≠ t) (hci : i ≤ c.val) (hci' : i ≤ c.rev.val)
    (hti : i ≤ t.val) (hti' : i ≤ t.rev.val) :
    IntegrallyCarries σ O i (Pi.single c 1) (Pi.single t 1) := by
  have hiso (a : Fin d) (ha : a.rev ≠ a) :
      signedForm σ hσ (Pi.single a 1) (Pi.single a 1) = 0 := by
    rw [signedForm_single_single, ite_eq_right ha]
  by_cases h1 : t = c
  · subst h1
    exact .refl _ _
  by_cases h2 : t = c.rev
  · subst h2
    refine integrallyCarries_of_pairing σ hσ hO (single_mem c) (single_mem _) (hiso c hc)
      (hiso _ ht) ?_ (single_rev_eq_zero hci') (single_rev_eq_zero hti')
    rw [signedForm_single_single, ite_eq_left rfl]
    exact neg_one_pow_eq_or L _
  have e1 : c.rev.rev ≠ c.rev := by rw [Fin.rev_rev]; exact fun h => hc h.symm
  have e2 : c.rev.rev ≠ t.rev := by rw [Fin.rev_rev]; exact fun h => h2 (by rw [h, Fin.rev_rev])
  have e3 : t.rev.rev ≠ c.rev := by rw [Fin.rev_rev]; exact h2
  have e4 : t.rev.rev ≠ t.rev := by rw [Fin.rev_rev]; exact fun h => ht h.symm
  have e5 : c.rev ≠ t.rev := fun h => h1 (Fin.rev_injective h).symm
  have e6 : c.rev.rev ≠ t := by rw [Fin.rev_rev]; exact fun h => h1 h.symm
  have hu : ∀ j, (Pi.single c.rev (1 : L) + Pi.single t.rev 1 : Fin d → L) j ∈ O :=
    fun j => O.add_mem (single_mem _ j) (single_mem _ j)
  have huo : ∀ j : Fin d, j.val < i →
      (Pi.single c.rev (1 : L) + Pi.single t.rev 1 : Fin d → L) j.rev = 0 := by
    intro j hj
    rw [Pi.add_apply, single_rev_eq_zero (by rwa [Fin.rev_rev]) j hj,
      single_rev_eq_zero (by rwa [Fin.rev_rev]) j hj, add_zero]
  have huu : signedForm σ hσ (Pi.single c.rev 1 + Pi.single t.rev 1)
      (Pi.single c.rev 1 + Pi.single t.rev 1) = 0 := by
    simp only [EpsilonHermitianForm.map_add_left, EpsilonHermitianForm.map_add_right,
      signedForm_single_single, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, add_zero]
  refine IntegrallyCarries.trans (y := Pi.single c.rev 1 + Pi.single t.rev 1) ?_ ?_
  · refine integrallyCarries_of_pairing σ hσ hO (single_mem c) hu (hiso c hc) huu ?_
      (single_rev_eq_zero hci') huo
    rw [EpsilonHermitianForm.map_add_right, signedForm_single_single, signedForm_single_single,
      ite_eq_left rfl, ite_eq_right e5, add_zero]
    exact neg_one_pow_eq_or L _
  · refine integrallyCarries_of_pairing σ hσ hO hu (single_mem t) huu (hiso t ht) ?_
      huo (single_rev_eq_zero hti')
    rw [EpsilonHermitianForm.map_add_left, signedForm_single_single, signedForm_single_single,
      ite_eq_right e6, ite_eq_left (Fin.rev_rev t), zero_add]
    exact neg_one_pow_eq_or L _

end Axes

section Pivot

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) (hσ : σ * σ = 1) {d : ℕ}
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)

/-- A nonzero isotropic vector attains its largest valuation at a noncentral
coordinate. At the central coordinate of odd size the form has the unit
coefficient `±1`, so a strictly larger central entry would make the vector
anisotropic. -/
theorem exists_pivot (hO : ∀ x, w x ≤ 1 → w (σ x) ≤ 1) {z : Fin d → L} (hz : z ≠ 0)
    (hzz : signedForm σ hσ z z = 0) (a : Fin d) (ha : a.rev ≠ a) :
    ∃ j₀ : Fin d, j₀.rev ≠ j₀ ∧ z j₀ ≠ 0 ∧ ∀ j, w (z j) ≤ w (z j₀) := by
  classical
  obtain ⟨j₀, hj₀, hmax⟩ := (Finset.univ.filter fun j : Fin d => j.rev ≠ j).exists_max_image
    (fun j => w (z j)) ⟨a, by simpa using ha⟩
  have hj₀' : j₀.rev ≠ j₀ := by simpa using hj₀
  have hmax' (k : Fin d) (hk : k.rev ≠ k) : w (z k) ≤ w (z j₀) := hmax k (by simpa using hk)
  have hall : ∀ j, w (z j) ≤ w (z j₀) := by
    intro j
    by_cases hj : j.rev = j
    swap
    · exact hmax' j hj
    by_contra hlt
    rw [not_le] at hlt
    have hzj : z j ≠ 0 := by
      intro h
      rw [h, map_zero] at hlt
      exact not_lt_zero hlt
    have hwj : w (z j) ≠ 0 := (Valuation.ne_zero_iff w).mpr hzj
    set u : Fin d → L := (z j)⁻¹ • z with hu
    have huk (k : Fin d) : u k = (z j)⁻¹ * z k := rfl
    have huu : signedForm σ hσ u u = 0 := by
      rw [hu, EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right, hzz,
        zero_mul, mul_zero]
    have hcentral (k : Fin d) (hk : k ≠ j) : k.rev ≠ k := by
      intro h
      apply hk
      have h1 := congrArg Fin.val h
      have h2 := congrArg Fin.val hj
      rw [Fin.val_rev] at h1 h2
      exact Fin.ext (by omega)
    have hsmall (k : Fin d) (hk : k ≠ j) : w (u k) < 1 := by
      rw [huk, map_mul, map_inv₀, inv_mul_lt_one₀ (zero_lt_iff.mpr hwj)]
      exact (hmax' k (hcentral k hk)).trans_lt hlt
    have hint (k : Fin d) : w (u k) ≤ 1 := by
      by_cases hk : k = j
      · rw [hk, huk, inv_mul_cancel₀ hzj, map_one]
      · exact (hsmall k hk).le
    rw [signedForm_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at huu
    have hj1 : u j * ((-1) ^ (j : ℕ) * σ (u j.rev)) = (-1) ^ (j : ℕ) := by
      rw [hj, huk, inv_mul_cancel₀ hzj, map_one, mul_one, one_mul]
    rw [hj1] at huu
    have hone : w ((-1 : L) ^ (j : ℕ)) = 1 := by
      rw [map_pow, Valuation.map_neg, map_one, one_pow]
    have hlt1 : w (∑ k ∈ Finset.univ.erase j, u k * ((-1) ^ (k : ℕ) * σ (u k.rev))) <
        w ((-1 : L) ^ (j : ℕ)) := by
      rw [hone]
      apply Valuation.map_sum_lt w one_ne_zero
      intro k hk
      have h2 : w ((-1) ^ (k : ℕ) * σ (u k.rev)) ≤ 1 := by
        rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
        exact hO _ (hint _)
      rw [map_mul]
      exact (mul_le_of_le_one_right' h2).trans_lt (hsmall k (Finset.ne_of_mem_erase hk))
    have hv := Valuation.map_add_eq_of_lt_left w hlt1
    rw [huu, map_zero, hone] at hv
    exact zero_ne_one hv
  refine ⟨j₀, hj₀', fun h0 => hz ?_, hall⟩
  funext j
  have h := hall j
  rw [h0, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

/-- The one-vector case of the column reduction: a nonzero isotropic vector
vanishing on the first and last `i` coordinates is carried into the line of
the `i`-th axis by an integral isometry preserving the first `i` axes. -/
theorem exists_integral_reduction (hO : ∀ x, w x ≤ 1 → w (σ x) ≤ 1) {i : Fin d}
    (hi : i.rev ≠ i) (hii : i.val ≤ i.rev.val) {z : Fin d → L} (hz : z ≠ 0)
    (hzz : signedForm σ hσ z z = 0) (hzo : ∀ j : Fin d, j < i → z j = 0 ∧ z j.rev = 0) :
    ∃ g : GeneralLinear d L, g ∈ groupOf σ d ∧
      g ∈ GeneralLinearGroup.integralSubgroup (Fin d) w.integer ∧
      g ∈ initialFlag L d i.val ∧ ∀ j : Fin d, i < j → (g.val *ᵥ z) j = 0 := by
  have hO' : ∀ x ∈ w.integer, σ x ∈ w.integer := fun x hx =>
    (Valuation.mem_integer_iff _ _).mpr (hO x ((Valuation.mem_integer_iff _ _).mp hx))
  obtain ⟨j₀, hj₀, hz₀, hmax⟩ := exists_pivot σ hσ w hO hz hzz i hi
  have hj₀i : i.val ≤ j₀.val := by
    by_contra h
    exact hz₀ (hzo j₀ (Fin.lt_def.mpr (by omega))).1
  have hj₀i' : i.val ≤ j₀.rev.val := by
    by_contra h
    exact hz₀ (by simpa using (hzo j₀.rev (Fin.lt_def.mpr (by omega))).2)
  set u : Fin d → L := (z j₀)⁻¹ • z with hu
  have huk (k : Fin d) : u k = (z j₀)⁻¹ * z k := rfl
  have huint : ∀ j, u j ∈ w.integer := fun j => by
    rw [Valuation.mem_integer_iff, huk, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax j) zero_le
  have huj₀ : u j₀ = 1 := by rw [huk, inv_mul_cancel₀ hz₀]
  have huu : signedForm σ hσ u u = 0 := by
    rw [hu, EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right, hzz,
      zero_mul, mul_zero]
  have huo : ∀ j : Fin d, j.val < i.val → u j.rev = 0 := fun j hj => by
    rw [huk, (hzo j (Fin.lt_def.mpr hj)).2, mul_zero]
  have hrr : j₀.rev.rev ≠ j₀.rev := by rw [Fin.rev_rev]; exact fun h => hj₀ h.symm
  have h1 : IntegrallyCarries σ w.integer i.val u (Pi.single j₀.rev 1) := by
    refine integrallyCarries_of_pairing σ hσ hO' huint (single_mem _) huu ?_ ?_ huo
      (single_rev_eq_zero (by rwa [Fin.rev_rev]))
    · rw [signedForm_single_single, ite_eq_right hrr]
    · rw [signedForm_single_right, Fin.rev_rev, huj₀, one_mul]
      exact neg_one_pow_eq_or L _
  have h2 : IntegrallyCarries σ w.integer i.val (Pi.single j₀.rev 1) (Pi.single i 1) :=
    integrallyCarries_single σ hσ hO' hrr hi hj₀i' (by rwa [Fin.rev_rev]) le_rfl hii
  obtain ⟨g, hg, hk, hf, hgu⟩ := h1.trans h2
  refine ⟨g, hg, hk, hf, fun j hj => ?_⟩
  have hz' : z = z j₀ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hz₀, one_smul]
  rw [hz', Matrix.mulVec_smul, hgu, Pi.smul_apply, Pi.single_eq_of_ne (ne_of_gt hj), smul_zero]

end Pivot

section Padic

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]

/-- The isotropic-flag coordinates of the signed unitary group: for `i < n` the
axis `i` pairs only with the axis `rev i`. -/
def flagCoordinates (b : Family) (n : ℕ) :
    IsotropicFlagCoordinates (points F E b n) E.Carrier (size b n) n
      (UnitaryGroup.ringInvo (conjugation F E).toAlgHom
        (involutive_of_mul_self _ (conjugation_sq F E)))
      (formSign (size b n)) where
  ρ := (points F E b n).subtype
  B := signedForm (conjugation F E) (conjugation_sq F E)
  size := two_mul_le_size b n
  axis i _ x := by
    rw [signedForm_single_left]
    simp
  invariant g x y :=
    (mem_groupOf_iff_signedForm _ (conjugation_sq F E) g.val).mp g.property x y

/-- Upper triangular unitary matrices lie in every standard parabolic. -/
theorem mem_standardParabolic_of_entries (b : Family) {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (g : points F E b n)
    (hg : ∀ i j : Index b n, j < i → j.val < n ∨ i.rev.val < n → g.val.val i j = 0) :
    g ∈ (standardParabolic F E b c).P := by
  change g.val ∈ (shape (cutLabel b c)).parabolic E.Carrier
  rw [mem_parabolic_iff E.Carrier (cutLabel_monotone c)]
  intro x y hxy
  have hyx : y < x := lt_of_not_ge fun h => (not_le.mpr hxy) (cutLabel_monotone c h)
  apply hg x y hyx
  have hs : size b n ≤ 2 * n + 1 := by cases b <;> simp [size]
  have := Fin.lt_def.mp hyx
  rw [Fin.val_rev]
  omega

variable [IsScalarTower (Padic p) F.Carrier E.Carrier]

/-- The nontrivial automorphism of `E/F` preserves the valuation ring of `E`. -/
theorem valuation_conjugation_le_one {x : E.Carrier}
    (hx : ValuativeRel.valuation E.Carrier x ≤ 1) :
    ValuativeRel.valuation E.Carrier (conjugation F E x) ≤ 1 :=
  (Ramification.Padic.integerAutomorphism E.canonicalTopologicalData F.Carrier
    (conjugation F E) ⟨x, hx⟩).property

/-- The stabilizer of the standard lattice reduces isotropic lines. -/
theorem reducesLines (b : Family) (n : ℕ) :
    (flagCoordinates F E b n).ReducesLines (integralModel F E b n) := by
  intro i hi z hz hzz hzo
  have hN := two_mul_le_size b n
  have hrev : i.val < i.rev.val := by rw [Fin.val_rev]; omega
  obtain ⟨g, hg, hk, hf, hz'⟩ := exists_integral_reduction (conjugation F E)
    (conjugation_sq F E) (ValuativeRel.valuation E.Carrier)
    (fun x hx => valuation_conjugation_le_one F E hx) (i := i)
    (fun h => by rw [h] at hrev; exact lt_irrefl _ hrev) hrev.le hz hzz hzo
  exact ⟨⟨⟨g, hg⟩, hk⟩, hf, hz'⟩

end Padic

/-- The stabilizer of the standard lattice is a compact model for every
standard parabolic of the p-adic quasi-split unitary group. -/
theorem unitaryIwasawa : UnitaryIwasawaStatement.{u, v} := by
  intro p _ F E _ _ _ b n c
  exact ⟨integralModel F E b n, isCompact_integralModel F E b n, isOpen_integralModel F E b n,
    long_mem_integralModel F E b c, fun g => (reducesLines F E b n).factor_of_entries
      (fun g hg => mem_standardParabolic_of_entries F E b c g hg) g⟩

end Langlands.Endoscopy.QuasiSplitUnitary
