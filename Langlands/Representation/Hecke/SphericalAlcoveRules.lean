import Langlands.Representation.Hecke.SphericalNormalized
import Langlands.Representation.Hecke.SphericalSectorCriterion

/-! # Alcove multiplication from double coset support and rank one indices -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open MeasureTheory MeasureTheory.Measure HeckeAlgebra HeckeAlgebra.Corner
open TestFunction HarishChandraSchwartz
open scoped ComplexConjugate Classical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]
  (I : OpenSubgroup G) (hI : IsCompact (I : Set G)) (μ : Measure G) [μ.IsHaarMeasure]

private theorem normalized_star {g : G} (hg : g ∉ I) {L : Subgroup G}
    (he : (L : Set G) = (I : Set G) ∪ doubleCosetSet I g) :
    star (normalized I hI μ g) = normalized I hI μ g := by
  have h (y : G) : y ∈ doubleCosetSet I g ↔ y ∈ L ∧ y ∉ I := by
    constructor
    · intro hy
      refine ⟨show y ∈ (L : Set G) by rw [he]; exact Or.inr hy, ?_⟩
      intro hy'
      apply hg
      change g ∈ (I : Set G)
      rw [← doubleCosetSet_one, ← doubleCosetSet_eq_of_mem I
        (show y ∈ doubleCosetSet I 1 by rw [doubleCosetSet_one]; exact hy'),
        doubleCosetSet_eq_of_mem I hy]
      exact mem_doubleCosetSet_self _ _
    · rintro ⟨hy, hy'⟩
      change y ∈ (L : Set G) at hy
      rw [he] at hy
      exact hy.resolve_left hy'
  apply Corner.ext'
  intro y
  rw [Corner.star_apply, normalized_real]
  have hh : y⁻¹ ∈ doubleCosetSet I g ↔ y ∈ doubleCosetSet I g := by simp only [h, inv_mem_iff]
  rw [normalized, Corner.smul_apply, Corner.smul_apply, massIndicator_apply, massIndicator_apply]
  by_cases hy : y ∈ doubleCosetSet I g <;> simp [hh, hy]

private theorem normalized_quad {g : G} (hg : g ∉ I) {L : Subgroup G}
    (he : (L : Set G) = (I : Set G) ∪ doubleCosetSet I g) :
    normalized I hI μ g * normalized I hI μ g = 1 +
      ((scale I g - (scale I g)⁻¹ : ℝ) : ℂ) • normalized I hI μ g := by
  have h := doubleCoset_quadratic_of_subgroup I hI μ g hg L he
  rw [← scale_normalized, ← scale_sq, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← sq, smul_smul] at h
  have hp : 0 < scale I g := lt_of_lt_of_le zero_lt_one (scale_ge I hI _)
  have hn : (scale I g : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  apply (smul_right_injective _ (pow_ne_zero 2 hn))
  dsimp only
  rw [h, smul_add, smul_smul, add_comm, Complex.ofReal_sub, Complex.ofReal_inv]
  have hc : ((scale I g : ℂ)^2 - 1) * (scale I g : ℂ) =
      (scale I g : ℂ)^2 * ((scale I g : ℂ) - (scale I g : ℂ)⁻¹) := by field_simp
  rw [hc]

private theorem normalized_mul_scalar {g h z : G}
    (hm : ∀ k ∈ I, g * k * h ∈ doubleCosetSet I z) :
    ∃ d : ℝ, 0 < d ∧ normalized I hI μ g * normalized I hI μ h =
      (d : ℂ) • normalized I hI μ z := by
  have he := hm 1 I.one_mem
  rw [mul_one] at he
  have hp (x : G) := lt_of_lt_of_le zero_lt_one (scale_ge I hI x)
  refine ⟨scale I g * scale I h / scale I z, div_pos (mul_pos (hp g) (hp h)) (hp z), ?_⟩
  have hn : (scale I z : ℂ) ≠ 0 := by exact_mod_cast (hp z).ne'
  rw [normalized, normalized, normalized, smul_mul_assoc, mul_smul_comm, smul_smul,
    massIndicator_mul I hI μ (g₁ := g) (g₂ := h) (by rwa [doubleCosetSet_eq_of_mem I he]),
    massIndicator_eq_of_mem _ _ _ he, smul_smul, Complex.ofReal_div, Complex.ofReal_mul,
    div_mul_cancel₀ _ hn]

variable [IsMulRightInvariant μ] [IsInvInvariant μ]

omit [T2Space G] [IsMulRightInvariant μ] in
private theorem cyclic (X Y : Corner μ I hI) : (X * Y) 1 = (Y * X) 1 :=
  identity_comm (toHeckeAlgebra μ I hI X) (toHeckeAlgebra μ I hI Y)

omit [T2Space G] in
private theorem scalar_one (X S Z : Corner μ I hI) {c : ℂ} {d : ℝ} (hd : 0 < d)
    (hS : star S = S) (hq : S * S = 1 + c • S) (hm : X * S = (d : ℂ) • Z)
    (hx : (star X * X) 1 = (1 : Corner μ I hI) 1)
    (hz : (star Z * Z) 1 = (1 : Corner μ I hI) 1) (ho : (star X * Z) 1 = 0) : d = 1 := by
  have h : (star (X * S) * (X * S)) 1 = (1 : Corner μ I hI) 1 := by
    rw [star_mul, hS, mul_assoc, cyclic, mul_assoc (star X), mul_assoc X, hq, mul_add,
      mul_one, mul_smul_comm, hm, mul_add, mul_smul_comm, mul_smul_comm]
    change (star X * X) 1 + c * ((d : ℂ) * (star X * Z) 1) = _
    rw [ho, mul_zero, mul_zero, add_zero, hx]
  rw [hm, star_smul, smul_mul_assoc, mul_smul_comm, Corner.smul_apply, Corner.smul_apply,
    hz, Complex.star_def, Complex.conj_ofReal, ← mul_assoc] at h
  have h1 : (1 : Corner μ I hI) 1 ≠ 0 := by
    rw [Corner.one_apply, Set.indicator_of_mem (show (1 : G) ∈ (I : Set G) from I.one_mem), mul_one]
    exact inv_ne_zero (compactOpen_complex_mass_ne_zero μ I hI)
  have he : (d : ℂ) * d = 1 := mul_right_cancel₀ h1 (h.trans (one_mul _).symm)
  have he' : d * d = 1 := by exact_mod_cast he
  nlinarith

variable {W : Type*} [Group W]

/-- The double coset information used from the building. -/
structure Cosets (P : Gallery W) (I : OpenSubgroup G) where
  rep : W → G
  one : rep 1 ∈ I
  inj : Function.Injective (fun w => doubleCosetSet I (rep w))
  panel : ∀ s, P.Simple s → rep s ∉ I ∧
    ∃ L : Subgroup G, (L : Set G) = (I : Set G) ∪ doubleCosetSet I (rep s)
  q : ℕ
  pos : 1 ≤ q
  index : ∀ s, P.Simple s → doubleCosetIndex I.toSubgroup (rep s) = q
  up : ∀ w s, P.Simple s → P.len (w * s) = P.len w + 1 →
    ∀ k ∈ I, rep w * k * rep s ∈ doubleCosetSet I (rep (w * s))

namespace Cosets

variable {I} {P : Gallery W} (D : Cosets P I)

def c : ℝ := Real.sqrt D.q - (Real.sqrt D.q)⁻¹

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem c_nonneg : 0 ≤ D.c := by
  have h : 1 ≤ Real.sqrt D.q := Real.one_le_sqrt.mpr (by exact_mod_cast D.pos)
  exact sub_nonneg.mpr ((inv_le_one_of_one_le₀ h).trans h)

abbrev N (w : W) := normalized I hI μ (D.rep w)

omit [IsMulRightInvariant μ] in
theorem orth (g h : W) : (star (D.N hI μ g) * D.N hI μ h) 1 =
    if g = h then (1 : Corner μ I hI) 1 else 0 := by
  split_ifs with he
  · subst h; exact normalized_diag I hI μ _
  · exact normalized_orth I hI μ (D.inj.ne he)

omit [IsMulRightInvariant μ] [IsInvInvariant μ] in
theorem quad (s : W) (hs : P.Simple s) : D.N hI μ s * D.N hI μ s =
    1 + (D.c : ℂ) • D.N hI μ s := by
  obtain ⟨hn, L, hL⟩ := D.panel s hs
  have h := normalized_quad I hI μ hn hL
  rw [scale, D.index _ hs] at h
  exact h

theorem rules : Rules P (D.N hI μ) (D.c : ℂ) where
  one := by
    have he : D.rep 1 ∈ doubleCosetSet I 1 := by rw [doubleCosetSet_one]; exact D.one
    exact (normalized_eq I hI μ he).trans (normalized_one I hI μ)
  quadratic := D.quad hI μ
  ascend w s hs he := by
    obtain ⟨hn, L, hL⟩ := D.panel s hs
    obtain ⟨d, hd, hm⟩ := normalized_mul_scalar I hI μ (D.up w s hs he)
    have hne : w ≠ w * s := by intro h; rw [← h] at he; omega
    have h1 := scalar_one I hI μ (D.N hI μ w) (D.N hI μ s) (D.N hI μ (w * s)) hd
      (normalized_star I hI μ hn hL) (D.quad hI μ _ hs) hm
      (normalized_diag I hI μ _) (normalized_diag I hI μ _) (normalized_orth I hI μ (D.inj.ne hne))
    rw [h1, Complex.ofReal_one, one_smul] at hm
    exact hm

omit [IsMulRightInvariant μ] [IsInvInvariant μ] in
theorem fixing {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hIK : I ≤ K)
    {s : W} (hs : P.Simple s) (hk : D.rep s ∈ K) : ∃ d : ℝ, 0 < d ∧
      (D.N hI μ s - (D.c : ℂ) • (1 : Corner μ I hI)) * Corner.inclusion μ K hK hI hIK 1 =
        (d : ℂ) • Corner.inclusion μ K hK hI hIK 1 := by
  have hp := lt_of_lt_of_le zero_lt_one (scale_ge I hI (D.rep s))
  refine ⟨(scale I (D.rep s))⁻¹, inv_pos.mpr hp, ?_⟩
  rw [sub_mul, smul_mul_assoc, one_mul, N, normalized_fix I hI μ hK hIK hk, ← sub_smul,
    scale, D.index _ hs, c, Complex.ofReal_sub, sub_sub_cancel]

end Cosets

end Langlands.Hecke.SphericalTranslation
