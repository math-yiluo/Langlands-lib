import Langlands.Representation.Hecke.SphericalSquareBound
import Langlands.Representation.Hecke.MassIndicatorProducts
import Langlands.Endoscopy.Weighted.FacetHeckeConvolution

/-! # Square-normalized double cosets -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open MeasureTheory MeasureTheory.Measure HeckeAlgebra HeckeAlgebra.Corner
open TestFunction HarishChandraSchwartz
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]
  (I : OpenSubgroup G) (hI : IsCompact (I : Set G)) (μ : Measure G) [μ.IsHaarMeasure]

def scale (g : G) := Real.sqrt (doubleCosetIndex I.toSubgroup g : ℝ)

include hI in
omit [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem scale_ge (g : G) : 1 ≤ scale I g := by
  have h := Nat.one_le_iff_ne_zero.mpr (doubleCosetIndex_ne_zero_of_compact_open I hI g)
  exact Real.one_le_sqrt.mpr (by exact_mod_cast h)

omit [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem scale_sq (g : G) : (scale I g : ℂ) ^ 2 = (doubleCosetIndex I.toSubgroup g : ℂ) := by
  rw [← Complex.ofReal_pow, scale, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

def normalized (g : G) : Corner μ I hI := (scale I g : ℂ) • massIndicator I hI μ g

theorem scale_normalized (g : G) :
    (scale I g : ℂ) • normalized I hI μ g = doubleCoset I hI μ g := by
  rw [normalized, smul_smul, ← sq, scale_sq, doubleCoset_eq_smul_massIndicator,
    doubleCoset_volume_ratio I hI]

theorem normalized_one : normalized I hI μ 1 = 1 := by
  have h : (doubleCosetIndex I.toSubgroup 1 : ℂ) = 1 := by
    rw [← doubleCoset_volume_ratio I hI μ, doubleCosetSet_one,
      mul_inv_cancel₀ (compactOpen_complex_mass_ne_zero μ I hI)]
  have h' : doubleCosetIndex I.toSubgroup 1 = 1 := by exact_mod_cast h
  simp [normalized, scale, h', massIndicator_one]

theorem normalized_eq {g h : G} (he : g ∈ doubleCosetSet I h) :
    normalized I hI μ g = normalized I hI μ h := by
  have hidx : (doubleCosetIndex I.toSubgroup g : ℂ) = (doubleCosetIndex I.toSubgroup h : ℂ) := by
    rw [← doubleCoset_volume_ratio I hI μ, ← doubleCoset_volume_ratio I hI μ,
      doubleCosetSet_eq_of_mem I he]
  have h' : doubleCosetIndex I.toSubgroup g = doubleCosetIndex I.toSubgroup h := by
    exact_mod_cast hidx
  rw [normalized, normalized, scale, scale, h', massIndicator_eq_of_mem I hI μ he]

theorem normalized_zero {g y : G} (hy : y ∉ doubleCosetSet I g) :
    normalized I hI μ g y = 0 := by
  rw [normalized, Corner.smul_apply, massIndicator_apply_of_notMem _ _ _ hy, mul_zero]

theorem normalized_real (g y : G) : conj (normalized I hI μ g y) = normalized I hI μ g y := by
  rw [normalized, Corner.smul_apply, massIndicator_apply]
  by_cases hy : y ∈ doubleCosetSet I g <;> simp [hy]

private theorem diag (g y : G) : conj (normalized I hI μ g y) * normalized I hI μ g y =
    (μ.real (I : Set G) : ℂ)⁻¹ * massIndicator I hI μ g y := by
  rw [normalized_real]
  conv => lhs; rhs; rw [normalized, Corner.smul_apply]
  rw [← mul_assoc, mul_comm _ (scale I g : ℂ)]
  conv => lhs; lhs; rw [← Corner.smul_apply, scale_normalized]
  by_cases hy : y ∈ doubleCosetSet I g
  · rw [doubleCoset_apply, Set.indicator_of_mem hy, mul_one]
  · rw [massIndicator_apply_of_notMem _ _ _ hy, mul_zero, mul_zero]

theorem normalized_fix {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (hIK : I ≤ K)
    {g : G} (hg : g ∈ K) :
    normalized I hI μ g * Corner.inclusion μ K hK hI hIK 1 =
      (scale I g : ℂ) • Corner.inclusion μ K hK hI hIK 1 := by
  rw [normalized, smul_mul_assoc]
  congr 1
  apply Corner.ext'
  intro x
  rw [Corner.mul_apply]
  change (∫ y, massIndicator I hI μ g y * (1 : Corner μ K hK) (y⁻¹ * x) ∂μ) =
    (1 : Corner μ K hK) x
  have hh (y : G) : massIndicator I hI μ g y * (1 : Corner μ K hK) (y⁻¹ * x) =
      massIndicator I hI μ g y * (1 : Corner μ K hK) x := by
    by_cases hy : y ∈ doubleCosetSet I g
    · obtain ⟨a, ha, b, hb, rfl⟩ := (mem_doubleCosetSet _ _ _).mp hy
      have hk := K.inv_mem (K.mul_mem (K.mul_mem (hIK ha) hg) (hIK hb))
      rw [Corner.leftInvariant μ K hK 1 ⟨_, hk⟩]
    · rw [massIndicator_apply_of_notMem _ _ _ hy, zero_mul, zero_mul]
  simp_rw [hh]
  rw [integral_mul_const, integral_massIndicator, one_mul]

variable [IsInvInvariant μ]

theorem normalized_diag (g : G) :
    (star (normalized I hI μ g) * normalized I hI μ g) 1 = (1 : Corner μ I hI) 1 := by
  let X := toHeckeAlgebra μ I hI (normalized I hI μ g)
  change (star X * X) 1 = _
  rw [identity_pairing]
  change (∫ y, conj (normalized I hI μ g y) * normalized I hI μ g y ∂μ) = _
  simp_rw [diag]
  rw [integral_const_mul, integral_massIndicator, Corner.one_apply,
    Set.indicator_of_mem (show (1 : G) ∈ (I : Set G) from I.one_mem)]

theorem normalized_orth {g h : G} (hne : doubleCosetSet I g ≠ doubleCosetSet I h) :
    (star (normalized I hI μ g) * normalized I hI μ h) 1 = 0 := by
  let X := toHeckeAlgebra μ I hI (normalized I hI μ g)
  let Y := toHeckeAlgebra μ I hI (normalized I hI μ h)
  change (star X * Y) 1 = _
  rw [identity_pairing]
  change (∫ y, conj (normalized I hI μ g y) * normalized I hI μ h y ∂μ) = _
  have h0 (y : G) : conj (normalized I hI μ g y) * normalized I hI μ h y = 0 := by
    by_cases hy : y ∈ doubleCosetSet I g
    · have hz : y ∉ doubleCosetSet I h := fun hh =>
        hne ((doubleCosetSet_eq_of_mem I hy).symm.trans (doubleCosetSet_eq_of_mem I hh))
      rw [normalized_zero _ _ _ hz, mul_zero]
    · rw [normalized_zero _ _ _ hy, map_zero, zero_mul]
  simp_rw [h0]
  exact integral_zero _ _

end Langlands.Hecke.SphericalTranslation
