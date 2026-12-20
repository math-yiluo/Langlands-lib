import Langlands.Galois.Local.AbsoluteDefinitions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The norm-integral lattice of the anisotropic binary plane -/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

open ValuativeRel

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Norm-integral binary vectors in the diagonal coordinates of the even orthogonal form. -/
def normPlane (d : F) : Set (F × F) :=
  {z | z.1 ^ 2 - d * z.2 ^ 2 ∈ (valuation F).integer}

namespace normPlane

variable (d : F)

theorem isOpen : IsOpen (normPlane d) :=
  (valuation F).isOpen_integer.preimage
    (show Continuous (fun z : F × F => z.1 ^ 2 - d * z.2 ^ 2) by fun_prop)

variable (hd : ∀ r : F, r ^ 2 ≠ d)

section Bounds

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

private theorem mem_iff (z : F × F) :
    z ∈ normPlane d ↔ ‖z.1 ^ 2 - d * z.2 ^ 2‖ ≤ 1 := by
  change valuation F (z.1 ^ 2 - d * z.2 ^ 2) ≤ 1 ↔ _
  simpa only [norm_one, map_one] using
    (LocalGalois.localNormedField_le F (z.1 ^ 2 - d * z.2 ^ 2) 1).symm

include hd in
private theorem lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ z : F × F, c * ‖z‖ ^ 2 ≤ ‖z.1 ^ 2 - d * z.2 ^ 2‖ := by
  let : ProperSpace (F × F) := FiniteDimensional.proper F (F × F)
  let f := fun z : F × F => ‖z.1 ^ 2 - d * z.2 ^ 2‖
  have hs : (Metric.sphere (0 : F × F) 1).Nonempty := by
    exact ⟨(1, 0), by simp [Prod.norm_def]⟩
  obtain ⟨a, ha, hm⟩ := (isCompact_sphere (0 : F × F) 1).exists_isMinOn hs
    (show Continuous f by unfold f; fun_prop).continuousOn
  have hp : 0 < f a := by
    apply norm_pos_iff.mpr
    intro he
    have h := sub_eq_zero.mp he
    by_cases hy : a.2 = 0
    · have hx : a.1 = 0 := by simpa [hy] using h
      simp [Prod.norm_def, hx, hy] at ha
    · exact hd (a.1 / a.2) (by rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)])
  refine ⟨f a, hp, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  have ht : ∃ t : F, ‖z‖ = ‖t‖ := by
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · exact ⟨z.2, max_eq_right h⟩
    · exact ⟨z.1, max_eq_left h⟩
  obtain ⟨t, ht⟩ := ht
  have ht' : 0 < ‖t‖ := ht ▸ norm_pos_iff.mpr hz
  have hu : t⁻¹ • z ∈ Metric.sphere (0 : F × F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, ht, inv_mul_cancel₀ ht'.ne']
  have hmin : f a ≤ f (t⁻¹ • z) := hm hu
  have he : f (t⁻¹ • z) = ‖z.1 ^ 2 - d * z.2 ^ 2‖ / ‖t‖ ^ 2 := by
    change ‖(t⁻¹ * z.1) ^ 2 - d * (t⁻¹ * z.2) ^ 2‖ = _
    rw [show (t⁻¹ * z.1) ^ 2 - d * (t⁻¹ * z.2) ^ 2 =
      (z.1 ^ 2 - d * z.2 ^ 2) / t ^ 2 by simp only [div_eq_mul_inv]; ring,
      norm_div, norm_pow]
  rw [he] at hmin
  rw [ht]
  exact (le_div_iff₀ (pow_pos ht' 2)).mp hmin

include hd in
theorem isCompact : IsCompact (normPlane d) := by
  let : ProperSpace (F × F) := FiniteDimensional.proper F (F × F)
  obtain ⟨c, hc, hb⟩ := lower_bound d hd
  apply (isCompact_closedBall (0 : F × F) (Real.sqrt (1 / c))).of_isClosed_subset
  · simp_rw [show normPlane d = {z : F × F | ‖z.1 ^ 2 - d * z.2 ^ 2‖ ≤ 1} from
      Set.ext (mem_iff d)]
    exact isClosed_le (by fun_prop) continuous_const
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc, mul_comm]
    exact (hb z).trans ((mem_iff d z).mp hz)

set_option maxHeartbeats 600000 in
include hd in
theorem trace_mem {x y : F} (h : (x, y) ∈ normPlane d) :
    2 * x ∈ (valuation F).integer := by
  obtain ⟨⟨u, v⟩, huv, hm⟩ := (isCompact d hd).exists_isMaxOn ⟨(x, y), h⟩
    (show Continuous (fun z : F × F => ‖2 * z.1‖) by fun_prop).continuousOn
  have hq : u ^ 2 - d * v ^ 2 ∈ (valuation F).integer := huv
  have hs : (u ^ 2 + d * v ^ 2, 2 * u * v) ∈ normPlane d := by
    change (u ^ 2 + d * v ^ 2) ^ 2 - d * (2 * u * v) ^ 2 ∈ (valuation F).integer
    rw [show (u ^ 2 + d * v ^ 2) ^ 2 - d * (2 * u * v) ^ 2 = (u ^ 2 - d * v ^ 2) ^ 2 by ring]
    exact Subring.pow_mem _ hq 2
  have hh : ‖2 * (u ^ 2 + d * v ^ 2)‖ ≤ ‖2 * u‖ := hm hs
  have ht : ‖2 * (u ^ 2 - d * v ^ 2)‖ ≤ 1 := by
    simpa only [norm_one] using (LocalGalois.localNormedField_le F _ 1).mpr
      (show valuation F (2 * (u ^ 2 - d * v ^ 2)) ≤ valuation F 1 by
        rw [map_one]
        exact (valuation F).integer.mul_mem
          (by rw [← one_add_one_eq_two]; exact add_mem (one_mem _) (one_mem _)) hq)
  have hl : ‖2 * u‖ ≤ 1 := by
    by_contra! hn
    have hle : ‖2 * u‖ ^ 2 ≤ ‖2 * u‖ := by
      rw [← norm_pow, show (2 * u) ^ 2 = 2 * (u ^ 2 + d * v ^ 2) + 2 * (u ^ 2 - d * v ^ 2) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hh (ht.trans hn.le))
    nlinarith
  have hx : ‖2 * x‖ ≤ ‖2 * u‖ := hm h
  change valuation F (2 * x) ≤ 1
  simpa only [map_one] using (LocalGalois.localNormedField_le F (2 * x) 1).mp
    (by simpa only [norm_one] using hx.trans hl)

end Bounds

section
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem zero_mem : (0 : F × F) ∈ normPlane d := by
  simp [normPlane]

theorem neg_mem {z : F × F} (hz : z ∈ normPlane d) : -z ∈ normPlane d := by
  simpa [normPlane] using hz

theorem conj_mem {x y : F} (h : (x, y) ∈ normPlane d) : (x, -y) ∈ normPlane d := by
  simpa [normPlane] using h

theorem smul_mem {z : F × F} (a : (valuation F).integer) (hz : z ∈ normPlane d) :
    a • z ∈ normPlane d := by
  change (a.val * z.1) ^ 2 - d * (a.val * z.2) ^ 2 ∈ (valuation F).integer
  rw [show (a.val * z.1) ^ 2 - d * (a.val * z.2) ^ 2 =
    a.val ^ 2 * (z.1 ^ 2 - d * z.2 ^ 2) by ring]
  exact (valuation F).integer.mul_mem ((valuation F).integer.pow_mem a.property 2) hz

end

include hd in
/-- The integral polar form of the binary norm, including in residue characteristic two. -/
theorem pairing_mem {x y u v : F} (h : (x, y) ∈ normPlane d) (k : (u, v) ∈ normPlane d) :
    2 * (x * u - d * y * v) ∈ (valuation F).integer := by
  apply trace_mem d hd (y := x * v - y * u)
  change (x * u - d * y * v) ^ 2 - d * (x * v - y * u) ^ 2 ∈ (valuation F).integer
  rw [show (x * u - d * y * v) ^ 2 - d * (x * v - y * u) ^ 2 =
    (x ^ 2 - d * y ^ 2) * (u ^ 2 - d * v ^ 2) by ring]
  exact (valuation F).integer.mul_mem h k

include hd in
theorem add_mem {z w : F × F} (hz : z ∈ normPlane d) (hw : w ∈ normPlane d) :
    z + w ∈ normPlane d := by
  change (z.1 + w.1) ^ 2 - d * (z.2 + w.2) ^ 2 ∈ (valuation F).integer
  rw [show (z.1 + w.1) ^ 2 - d * (z.2 + w.2) ^ 2 =
    (z.1 ^ 2 - d * z.2 ^ 2) + (w.1 ^ 2 - d * w.2 ^ 2) +
      2 * (z.1 * w.1 - d * z.2 * w.2) by ring]
  exact (valuation F).integer.add_mem ((valuation F).integer.add_mem hz hw)
    (pairing_mem d hd hz hw)

include hd in
theorem sub_mem {z w : F × F} (hz : z ∈ normPlane d) (hw : w ∈ normPlane d) :
    z - w ∈ normPlane d := by
  rw [sub_eq_add_neg]
  exact add_mem d hd hz (neg_mem d hw)

end normPlane

/-- The compact open submodule cut out by the anisotropic binary norm. -/
def normLattice (d : F) (hd : ∀ r : F, r ^ 2 ≠ d) :
    Submodule (valuation F).integer (F × F) where
  carrier := normPlane d
  zero_mem' := normPlane.zero_mem d
  add_mem' := normPlane.add_mem d hd
  smul_mem' a _ := normPlane.smul_mem d a

end Langlands.Endoscopy.EvenOrthogonal
