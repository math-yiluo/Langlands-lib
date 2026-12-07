import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoWeightVectors
import Langlands.Representation.Archimedean.RealSmallOrthogonalHaar
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible

/-!
# `K`-finite functions of a real principal series of `GL_2(ℝ)`

For a complex character datum `d` with exponent `t`, `m = |weight d|` and `k = m + 1`, the
weight vectors `P_j = |det|^{t - 3k/2 + 1} det^k β^{m - 1 - j} β̄^j` (`j ∈ ℤ`) lie in the
smooth principal series of `(cLow d, cHigh d)`. This module shows that they are `K`-finite and
that they span its `K`-finite functions. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoPrincipalKFinite

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion
open Langlands.NormalizedIntertwining.Archimedean.GLTwoWeightVectors
open Langlands.Archimedean.RealBlockFourierFinite

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => Langlands.GeneralLinear 2 ℝ

/-! ## The group `O(2)` inside `GL_2(ℝ)` -/

/-- Every element of `O(2)` is a rotation or a rotation followed by `ε = diag(-1, 1)`. -/
theorem unitaryCompact_two_cases {k : GL2} (hk : k ∈ unitaryCompact ℝ 2) :
    ∃ θ : ℝ, k = blockRotation 2 0 θ ∨ k = blockRotation 2 0 θ * epsUnit := by
  obtain ⟨θ, h | h⟩ := RealSmallOrthogonalHaar.orthogonal_two_cases ⟨(k : M2), hk⟩
  · exact ⟨θ, .inl (Units.ext (congrArg Subtype.val h))⟩
  · refine ⟨θ, .inr (Units.ext ?_)⟩
    have h1 := congrArg Subtype.val h
    refine h1.trans ?_
    rw [Units.val_mul, coe_epsUnit]
    change (blockRotation 2 0 θ : M2) * _ = _
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signReflection_val]

/-- The sign units `(-1, 1)` and `(-1, -1)` of the diagonal torus. -/
def epsDiag : Fin 2 → ℝˣ := ![-1, 1]

def negDiag : Fin 2 → ℝˣ := fun _ => -1

theorem epsUnit_eq : epsUnit = Iwasawa.diagonalUnits epsDiag *
    ((1 : upperUnipotent 2 ℝ) : GL2) := by
  apply Units.ext
  rw [Units.val_mul, coe_epsUnit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Iwasawa.diagonalUnits, epsDiag]

theorem rot_pi_eq : blockRotation 2 0 Real.pi = Iwasawa.diagonalUnits negDiag *
    ((1 : upperUnipotent 2 ℝ) : GL2) := by
  apply Units.ext
  rw [Units.val_mul, rot_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Iwasawa.diagonalUnits, negDiag]

/-- A principal series function of `GL_2(ℝ)` is determined by its values on rotations. -/
theorem eq_of_forall_rot {χ : ℕ → ℝˣ → ℂ} {f₁ f₂ : GL2 → ℂ}
    (h₁ : f₁ ∈ principalSeries ℝ 2 χ) (h₂ : f₂ ∈ principalSeries ℝ 2 χ)
    (h : ∀ θ : ℝ, f₁ (blockRotation 2 0 θ) = f₂ (blockRotation 2 0 θ)) : f₁ = f₂ := by
  refine PrincipalSeries.eq_of_eqOn_unitaryCompact_of_mem_principalSeries h₁ h₂ fun k hk => ?_
  obtain ⟨θ, rfl | rfl⟩ := unitaryCompact_two_cases hk
  · exact h θ
  · rw [rot_mul_epsUnit, epsUnit_eq, h₁.2, h₂.2, h]

/-- For a principal series function, `f(r(θ + π)) = χ(-1, -1) f(r(θ))`. -/
theorem rot_add_pi {χ : ℕ → ℝˣ → ℂ} {f : GL2 → ℂ} (hf : f ∈ principalSeries ℝ 2 χ) (θ : ℝ) :
    f (blockRotation 2 0 (θ + Real.pi)) =
      principalSeriesCharacter ℝ 2 χ negDiag * f (blockRotation 2 0 θ) := by
  rw [add_comm, RealBlockRotation.blockRotation_add, rot_pi_eq, hf.2]

/-! ## The weight vectors -/

/-- The characters `(cLow d, cHigh d)` of the principal series. -/
abbrev psChar (d : ComplexCharacterData) : ℕ → ℝˣ → ℂ :=
  realPositionCharacter
    [.character (RealTemperedForm.cLow d), .character (RealTemperedForm.cHigh d)]

/-- `P_j = |det|^{t - 3k/2 + 1} det^k β^{m - 1 - j} β̄^j` with `m = |weight d|`, `k = m + 1`. -/
def psVector (d : ComplexCharacterData) (j : ℤ) : GL2 → ℂ :=
  weightVector (d.exponent - 3 * ((d.weight.natAbs + 1 : ℕ) : ℂ) / 2 + 1)
    (d.weight.natAbs + 1) ((d.weight.natAbs : ℤ) - 1 - j) j

theorem psVector_mem (d : ComplexCharacterData) (j : ℤ) :
    psVector d j ∈ principalSeries ℝ 2 (psChar d) :=
  weightVector_mem_principalSeries d _ _ (by ring)

/-- `P_j` has right weight `2j - m + 1`. -/
theorem psVector_mul_rot (d : ComplexCharacterData) (j : ℤ) (θ : ℝ) (g : GL2) :
    psVector d j (g * blockRotation 2 0 θ) =
      expMode (2 * j - d.weight.natAbs + 1) θ * psVector d j g := by
  unfold psVector
  rw [weightVector_mul_rot, expMode]
  congr 2
  push_cast
  ring

theorem psVector_rot (d : ComplexCharacterData) (j : ℤ) (θ : ℝ) :
    psVector d j (blockRotation 2 0 θ) = expMode (2 * j - d.weight.natAbs + 1) θ := by
  have h := psVector_mul_rot d j θ 1
  rwa [one_mul, psVector, weightVector_one, mul_one] at h

theorem bottomEntry_mul_epsUnit (y : M2) :
    bottomEntry (y * (epsUnit : M2)) = starRingEnd ℂ (bottomEntry y) := by
  simp [bottomEntry, coe_epsUnit, Matrix.mul_apply, Fin.sum_univ_two, map_sub,
    Complex.conj_ofReal]

theorem weightVector_mul_epsUnit (a : ℂ) (q : ℕ) (u v : ℤ) (g : GL2) :
    weightVector a q u v (g * epsUnit) = (-1) ^ q * weightVector a q v u g := by
  unfold weightVector weightFormula
  have hdet : ((g * epsUnit : GL2) : M2).det = -(g : M2).det := by
    rw [Units.val_mul, Matrix.det_mul, coe_epsUnit, Matrix.det_fin_two_of]
    ring
  rw [hdet, Units.val_mul, bottomEntry_mul_epsUnit, Complex.conj_conj, abs_neg,
    Complex.ofReal_neg, neg_pow]
  ring

/-- Right translation by `ε` exchanges `P_j` and `P_{m - 1 - j}` up to the sign `(-1)^k`. -/
theorem psVector_mul_epsUnit (d : ComplexCharacterData) (j : ℤ) (g : GL2) :
    psVector d j (g * epsUnit) =
      (-1) ^ (d.weight.natAbs + 1) * psVector d ((d.weight.natAbs : ℤ) - 1 - j) g := by
  unfold psVector
  rw [weightVector_mul_epsUnit, sub_sub_cancel]

/-- The functions `P_j` are `K`-finite: their right `O(2)`-translates lie in the span of `P_j`
and `P_{m - 1 - j}`. -/
theorem psVector_mem_kFiniteFunctions (d : ComplexCharacterData) (j : ℤ) :
    psVector d j ∈ kFiniteFunctions (principalSeries ℝ 2 (psChar d)) (unitaryCompact ℝ 2) := by
  refine Submodule.mem_inf.mpr ⟨psVector_mem d j, ?_⟩
  rw [mem_kFiniteVectors_iff]
  set W := Submodule.span ℂ ({psVector d j, psVector d ((d.weight.natAbs : ℤ) - 1 - j)} :
    Set (GL2 → ℂ))
  have hW : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨θ, rfl | rfl⟩ := unitaryCompact_two_cases hk
  · have e : Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ) (psVector d j) =
        expMode (2 * j - d.weight.natAbs + 1) θ • psVector d j := by
      funext g
      exact psVector_mul_rot d j θ g
    change Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ) (psVector d j) ∈ W
    rw [e]
    exact W.smul_mem _ (Submodule.subset_span (by simp))
  · have e : Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ * epsUnit) (psVector d j) =
        ((-1) ^ (d.weight.natAbs + 1) * expMode (2 * ((d.weight.natAbs : ℤ) - 1 - j) -
          d.weight.natAbs + 1) θ) • psVector d ((d.weight.natAbs : ℤ) - 1 - j) := by
      funext g
      change psVector d j (g * (blockRotation 2 0 θ * epsUnit)) = _
      rw [← mul_assoc, psVector_mul_epsUnit, psVector_mul_rot, Pi.smul_apply, smul_eq_mul]
      ring
    change Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ * epsUnit) (psVector d j) ∈ W
    rw [e]
    exact W.smul_mem _ (Submodule.subset_span (by simp))

/-! ## Spanning -/

theorem expMode_pi (z : ℤ) : expMode z Real.pi = (-1 : ℂ) ^ z := by
  rw [expMode, mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem expMode_add (z : ℤ) (θ φ : ℝ) : expMode z (θ + φ) = expMode z θ * expMode z φ := by
  rw [expMode, expMode, expMode, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem half_one_add_neg_one_zpow (z : ℤ) :
    (1 + (-1 : ℂ) ^ z) / 2 = if Even z then 1 else 0 := by
  rcases Int.even_or_odd z with h | h
  · norm_num [h.neg_one_zpow, h]
  · norm_num [h.neg_one_zpow, Int.not_even_iff_odd.mpr h]

/-- The functions `P_j` span the `K`-finite functions of the principal series of
`(cLow d, cHigh d)`. -/
theorem mem_span_psVector (d : ComplexCharacterData) {f : GL2 → ℂ}
    (hf : f ∈ kFiniteFunctions (principalSeries ℝ 2 (psChar d)) (unitaryCompact ℝ 2)) :
    f ∈ Submodule.span ℂ (Set.range (psVector d)) := by
  obtain ⟨hPS, hK⟩ := Submodule.mem_inf.mp hf
  obtain ⟨D, -, hsum⟩ := exists_eq_sum_blockFourierCoefficient (N := 2) (p := 0) (by norm_num)
    hPS.1.continuous hK
  set S := Finset.Icc (-(D : ℤ)) D
  set a : ℤ → ℂ := fun n => blockFourierCoefficient 2 0 n f 1
  set c : ℤ → ℂ := fun n => if Even (n + (d.weight.natAbs : ℤ) - 1) then
    (2 * (Real.pi : ℂ))⁻¹ * a n else 0 with hc_def
  have hhPS : (∑ n ∈ S, c n • psVector d ((n + (d.weight.natAbs : ℤ) - 1) / 2)) ∈
      principalSeries ℝ 2 (psChar d) :=
    Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (psVector_mem d _)
  suffices hfh : f = ∑ n ∈ S, c n • psVector d ((n + (d.weight.natAbs : ℤ) - 1) / 2) by
    rw [hfh]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  -- the expansion of `f` on rotations
  have e1 : ∀ φ : ℝ, f (blockRotation 2 0 φ) =
      (2 * (Real.pi : ℂ))⁻¹ * ∑ n ∈ S, a n * expMode n φ := fun φ => by
    have := hsum 1 (one_mem _) φ
    rwa [mul_one] at this
  -- the central sign `χ(-1, -1)`
  obtain ⟨C, hCdef⟩ : ∃ C, principalSeriesCharacter ℝ 2 (psChar d) negDiag = C := ⟨_, rfl⟩
  have hC : C = expMode (1 - (d.weight.natAbs : ℤ)) Real.pi := by
    have h0 := rot_add_pi (psVector_mem d 0) 0
    rw [zero_add, psVector_rot, psVector_rot, hCdef] at h0
    have h1 : expMode (2 * 0 - (d.weight.natAbs : ℤ) + 1) 0 = 1 := by simp [expMode]
    rw [h1, mul_one] at h0
    rw [show (1 : ℤ) - d.weight.natAbs = 2 * 0 - d.weight.natAbs + 1 by ring]
    exact h0.symm
  have hC0 : C ≠ 0 := by
    rw [hC, expMode]
    exact Complex.exp_ne_zero _
  apply eq_of_forall_rot hPS hhPS
  intro θ
  have hpar := rot_add_pi hPS θ
  rw [hCdef] at hpar
  have hf2 : f (blockRotation 2 0 θ) =
      (f (blockRotation 2 0 θ) + C⁻¹ * f (blockRotation 2 0 (θ + Real.pi))) / 2 := by
    rw [hpar, ← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
    ring
  rw [hf2, e1, e1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, psVector_rot, expMode_add]
  have hsign : C⁻¹ * expMode n Real.pi = (-1 : ℂ) ^ (n + (d.weight.natAbs : ℤ) - 1) := by
    rw [hC, expMode_pi, expMode_pi, ← zpow_neg, ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  calc _ = (2 * (Real.pi : ℂ))⁻¹ * a n * expMode n θ *
        ((1 + C⁻¹ * expMode n Real.pi) / 2) := by ring
    _ = _ := by
      rw [hsign, half_one_add_neg_one_zpow]
      simp only [hc_def]
      split_ifs with he
      · rw [Int.two_mul_ediv_two_of_even he,
          show n + (d.weight.natAbs : ℤ) - 1 - d.weight.natAbs + 1 = n by ring]
        ring
      · ring

end Langlands.NormalizedIntertwining.Archimedean.GLTwoPrincipalKFinite
