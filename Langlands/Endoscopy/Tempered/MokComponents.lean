import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.QuotientGroup

/-! # Component groups in the three remaining cases of Mok §7.4

The component groups `𝒮_φ = π₀(S_φ / Z(Ĝ)^Γ)` of the three cases (7.4.1)–(7.4.3)
of Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, §7.4, in the description (3.4.15) of that paper: sign vectors on the
orthogonal factors `O(l_i, ℂ)` of `S_φ`, modulo the image `σ` of the central element
`-1`. With them, the subgroup `𝒮_{φ_M}` of functions supported on the factors of
odd size, the elliptic set `𝒮_{φ,ell}` of case (1), and the range statement of
Mok, Remark 7.4.2: the summation range of the global identity of Mok,
Proposition 7.4.1, is a torsor under `𝒮_{φ_M}`; in case (1) it is `𝒮_{φ,ell}`, in
cases (2) and (3) it is all of `𝒮_φ = 𝒮_{φ_M}`. -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered
namespace MokComponents

variable {ι : Type*}

/-- The image `σ` of the central element `-1 ∈ Z(Ĝ)^Γ` in the sign vectors on the
orthogonal factors `O(l_i, ℂ)`: the determinant of `-1` on `O(l_i, ℂ)` is `-1`
exactly when `l_i` is odd (`odd i = true`). -/
def centralSign (odd : ι → Bool) : ι → ℤˣ :=
  fun i => if odd i then -1 else 1

/-- The component group `𝒮_φ = Σ / ⟨σ⟩` of Mok (3.4.15), where `Σ = (ℤˣ)^ι` records
the determinants on the orthogonal factors `O(l_i, ℂ)` (the symplectic and general
linear factors are connected). -/
abbrev Components (odd : ι → Bool) : Type _ :=
  (ι → ℤˣ) ⧸ Subgroup.zpowers (centralSign odd)

/-- The subgroup `Σ¹` of sign vectors supported on the factors of odd size. -/
def oddSupported (odd : ι → Bool) : Subgroup (ι → ℤˣ) where
  carrier := {x | ∀ i, odd i = false → x i = 1}
  mul_mem' {x y} hx hy i hi := by
    simp [hx i hi, hy i hi]
  one_mem' i _ := rfl
  inv_mem' {x} hx i hi := by
    simp [hx i hi]

/-- The subgroup `𝒮_{φ_M}` of `𝒮_φ`, the image of `Σ¹`, for `M` the Levi subgroup
with `φ_M ∈ Φ_2(M)` (Mok, the discussion after (3.4.15)). -/
def levi (odd : ι → Bool) : Subgroup (Components odd) :=
  (oddSupported odd).map (QuotientGroup.mk' _)

/-- A finite set `T` of a group `S` is a torsor under the subgroup `H` acting by
multiplication: `T` is nonempty and, for any base point `x₀ ∈ T`, an element `x`
lies in `T` exactly when `x * x₀⁻¹ ∈ H`. -/
def IsTorsor {S : Type*} [Group S] (H : Subgroup S) (T : Finset S) : Prop :=
  T.Nonempty ∧ ∀ x₀ ∈ T, ∀ x : S, x ∈ T ↔ x * x₀⁻¹ ∈ H

/-- If every orthogonal factor has odd size, `𝒮_{φ_M} = 𝒮_φ`. -/
theorem levi_eq_top_of_forall_odd {odd : ι → Bool} (h : ∀ i, odd i = true) :
    levi odd = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨a, fun i hi => ?_, rfl⟩
  rw [h i] at hi
  exact absurd hi (by decide)

/-- If `𝒮_{φ_M} = 𝒮_φ`, the whole of `𝒮_φ` is a torsor under `𝒮_{φ_M}`. -/
theorem isTorsor_univ {S : Type*} [Group S] [Fintype S] {H : Subgroup S} (h : H = ⊤) :
    IsTorsor H (Finset.univ : Finset S) := by
  subst h
  exact ⟨⟨1, Finset.mem_univ _⟩, fun _ _ _ => by simp⟩

/-! ## Case (1): `S_φ = O(2, ℂ)^q × O(1, ℂ)^{r-q}` -/

/-- The sizes in case (1), (7.4.1): the factors `i < q` are `O(2, ℂ)` (even), the
factors `q ≤ i < r` are `O(1, ℂ)` (odd). -/
def odd1 (q r : ℕ) : Fin r → Bool :=
  fun i => decide (q ≤ (i : ℕ))

/-- The component group `𝒮_φ` in case (1), (7.4.1). -/
abbrev Case1 (q r : ℕ) : Type := Components (odd1 q r)

/-- The sign vectors whose coordinates on the factors `O(2, ℂ)` are all `-1`. -/
def ellSigns (q r : ℕ) : Finset (Fin r → ℤˣ) :=
  Finset.univ.filter fun x => ∀ i : Fin r, (i : ℕ) < q → x i = -1

/-- The elliptic set `𝒮_{φ,ell}` in case (1): the components whose coordinates on the
factors `O(2, ℂ)` are all `-1`. A semisimple `s = (s_i)` has finite centralizer in
`S_φ^0 = SO(2, ℂ)^q` exactly when no `s_i` (`i < q`) lies in `SO(2, ℂ)`; the central
sign `σ` is trivial on these coordinates, so the condition descends to `𝒮_φ`. -/
def ell1 (q r : ℕ) : Finset (Case1 q r) :=
  (ellSigns q r).image (QuotientGroup.mk' _)

/-- The parameter `t` of Mok (6.2.1): `t = 0` if `r = q` and `t = 1` if `r > q`. -/
def tIndex (q r : ℕ) : ℕ :=
  if r = q then 0 else 1

theorem centralSign_odd1_apply_of_lt {q r : ℕ} {i : Fin r} (h : (i : ℕ) < q) :
    centralSign (odd1 q r) i = 1 := by
  simp [centralSign, odd1, Nat.not_le.mpr h]

/-- Mok, Remark 7.4.2, case (1): `𝒮_{φ,ell}` is a torsor under `𝒮_{φ_M}`. -/
theorem isTorsor_ell1 (q r : ℕ) : IsTorsor (levi (odd1 q r)) (ell1 q r) := by
  have hmem : ∀ a : Fin r → ℤˣ, a ∈ ellSigns q r ↔ ∀ i : Fin r, (i : ℕ) < q → a i = -1 := by
    intro a
    simp [ellSigns]
  refine ⟨⟨QuotientGroup.mk' _ (fun i => if (i : ℕ) < q then -1 else 1),
    Finset.mem_image_of_mem _ ((hmem _).2 fun i hi => by simp [hi])⟩, ?_⟩
  intro x₀ h₀ x
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 h₀
  rw [hmem] at ha₀
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  constructor
  · intro hx
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hx
    rw [hmem] at hb
    refine ⟨b * a₀⁻¹, fun i hi => ?_, ?_⟩
    · have hi' : (i : ℕ) < q := by
        simpa [odd1] using hi
      simp [hb i hi', ha₀ i hi']
    · simp only [QuotientGroup.mk'_apply, map_mul, map_inv] at hba ⊢
      rw [hba]
  · rintro ⟨b, hb, hba⟩
    refine Finset.mem_image.2 ⟨b * a₀, (hmem _).2 fun i hi => ?_, ?_⟩
    · have hi' : odd1 q r i = false := by
        simp [odd1, Nat.not_le.mpr hi]
      simp [hb i hi', ha₀ i hi]
    · have : (QuotientGroup.mk' _ b : Case1 q r) = (a : Case1 q r) * (a₀ : Case1 q r)⁻¹ := hba
      simp only [map_mul, this, QuotientGroup.mk'_apply, inv_mul_cancel_right]

/-- The order of `𝒮_φ` in case (1) is `2^{r-t}`, as in Mok (6.2.1). -/
theorem card_case1 {q r : ℕ} (hqr : q ≤ r) :
    Nat.card (Case1 q r) = 2 ^ (r - tIndex q r) := by
  have hSig : Nat.card (Fin r → ℤˣ) = 2 ^ r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp
  have key := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (centralSign (odd1 q r)))
  rw [hSig, Nat.card_zpowers] at key
  by_cases h : r = q
  · subst h
    have hσ : centralSign (odd1 r r) = 1 := by
      funext i
      exact centralSign_odd1_apply_of_lt i.2
    have hord : orderOf (centralSign (odd1 r r)) = 1 := by
      rw [hσ, orderOf_one]
    rw [hord, mul_one] at key
    rw [tIndex, ite_eq_left rfl, Nat.sub_zero]
    exact key.symm
  · have hlt : q < r := lt_of_le_of_ne hqr (Ne.symm h)
    have hσ1 : centralSign (odd1 q r) ≠ 1 := by
      intro hσ
      have := congrFun hσ ⟨q, hlt⟩
      simp [centralSign, odd1] at this
    have hσ2 : centralSign (odd1 q r) ^ 2 = 1 := by
      funext i
      simp only [centralSign, Pi.pow_apply, Pi.one_apply]
      split_ifs <;> simp
    have hord : orderOf (centralSign (odd1 q r)) = 2 :=
      orderOf_eq_prime hσ2 hσ1
    rw [hord] at key
    have h2 : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h2] at key
    have := Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) key
    rw [tIndex, ite_eq_right h]
    exact this.symm

/-! ## Cases (2) and (3): `𝒮_{φ_M} = 𝒮_φ` -/

/-- The orthogonal factors in case (2), (7.4.2): `S_φ = Sp(2, ℂ) × O(1, ℂ)^{r-1}`; the
factor `Sp(2, ℂ)` (index `0`) is connected, and the orthogonal factors are the
`r - 1` factors `O(1, ℂ)` (indices `i ≠ 0`), all of odd size. -/
def odd2 (r : ℕ) : {i : Fin r // (i : ℕ) ≠ 0} → Bool :=
  fun _ => true

/-- The component group `𝒮_φ` in case (2), (7.4.2). -/
abbrev Case2 (r : ℕ) : Type := Components (odd2 r)

/-- The orthogonal factors in case (3), (7.4.3): `S_φ = O(3, ℂ) × O(1, ℂ)^{r-1}`, the
factor `O(3, ℂ)` having index `0`; all have odd size. -/
def odd3 (r : ℕ) : Fin r → Bool :=
  fun _ => true

/-- The component group `𝒮_φ` in case (3), (7.4.3). -/
abbrev Case3 (r : ℕ) : Type := Components (odd3 r)

/-- Mok, Remark 7.4.2, case (2): `𝒮_{φ_M} = 𝒮_φ`. -/
theorem levi_case2 (r : ℕ) : levi (odd2 r) = ⊤ :=
  levi_eq_top_of_forall_odd fun _ => rfl

/-- Mok, Remark 7.4.2, case (3): `𝒮_{φ_M} = 𝒮_φ`. -/
theorem levi_case3 (r : ℕ) : levi (odd3 r) = ⊤ :=
  levi_eq_top_of_forall_odd fun _ => rfl

/-- In case (2) the summation range, all of `𝒮_φ`, is a torsor under `𝒮_{φ_M}`. -/
theorem isTorsor_case2 (r : ℕ) : IsTorsor (levi (odd2 r)) (Finset.univ : Finset (Case2 r)) :=
  isTorsor_univ (levi_case2 r)

/-- In case (3) the summation range, all of `𝒮_φ`, is a torsor under `𝒮_{φ_M}`. -/
theorem isTorsor_case3 (r : ℕ) : IsTorsor (levi (odd3 r)) (Finset.univ : Finset (Case3 r)) :=
  isTorsor_univ (levi_case3 r)

end MokComponents
end Langlands.Endoscopy.Tempered
