import Langlands.Endoscopy.Weighted.RestrictedCoroot
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer

/-! # The integral dual of a restricted root arrangement -/

noncomputable section
open Classical
open scoped RealInnerProductSpace nonZeroDivisors
namespace Langlands.Endoscopy.Weighted.LeviRootCoordinates

/-- Fewer than `p` nonzero homomorphisms to the prime field have a common
point of nonvanishing, even if their domain is just an additive group. -/
theorem exists_avoid_kernels {A J : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    (f : J → A →+ ZMod p) (hf : ∀ j, ∃ x, f j x ≠ 0)
    (s : Finset J) (hs : s.card < p) : ∃ x, ∀ j ∈ s, f j x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := hf i
    obtain ⟨y, hy⟩ := ih ((Finset.card_le_card (Finset.subset_insert i s)).trans_lt hs)
    let bad (j : J) := -f j y / f j x
    have hcard : ((insert i s).image bad).card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      exact Finset.card_image_le.trans_lt hs
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨y + k.val • x, ?_⟩
    intro j hj he
    rw [map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] at he
    by_cases h : f j x = 0
    · rw [h, mul_zero, add_zero] at he
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hx h
      · exact hy j hjs he
    · apply hk
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      exact (div_eq_iff h).mpr (neg_eq_of_add_eq_zero_right he)

variable {ι I : Type} [Fintype ι] [SemilatticeSup ι] [OrderBot ι] [OrderTop ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : LeviSpaces ι E} (C : LeviRootCoordinates D I)

/-- Vectors pairing integrally with every restricted root. -/
def integralDual : AddSubgroup E where
  carrier := {u | ∀ α ∈ C.characters, ∃ m : ℤ, ⟪C.vec α, u⟫ = m}
  zero_mem' := by
    intro α _
    exact ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy α hα
    obtain ⟨m, hm⟩ := hx α hα
    obtain ⟨n, hn⟩ := hy α hα
    exact ⟨m + n, by rw [inner_add_right, hm, hn, Int.cast_add]⟩
  neg_mem' := by
    intro x hx α hα
    obtain ⟨m, hm⟩ := hx α hα
    exact ⟨-m, by rw [inner_neg_right, hm, Int.cast_neg]⟩

/-- Integral evaluation of a restricted root. -/
def pairing (α : C.characters) : C.integralDual →+ ℤ where
  toFun u := (u.property α α.property).choose
  map_zero' := by
    apply Int.cast_injective (α := ℝ)
    rw [← ((0 : C.integralDual).property α α.property).choose_spec, Int.cast_zero]
    exact inner_zero_right _
  map_add' x y := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, ← ((x + y).property α α.property).choose_spec,
      ← (x.property α α.property).choose_spec, ← (y.property α α.property).choose_spec]
    exact inner_add_right _ _ _

theorem pairing_cast (α : C.characters) (u : C.integralDual) :
    (C.pairing α u : ℝ) = ⟪C.vec α, (u : E)⟫ :=
  (u.property α α.property).choose_spec.symm

theorem exists_regular_mod {p : ℕ} [Fact p.Prime] (hp : C.row.R.card < p) :
    ∃ u : C.integralDual, ∀ α : C.characters, ¬ (p : ℤ) ∣ C.pairing α u := by
  let f (α : C.characters) := (Int.castAddHom (ZMod p)).comp (C.pairing α)
  have hf (α : C.characters) : ∃ x, f α x ≠ 0 := by
    obtain ⟨x, hi, hlo, hhi⟩ := C.exists_integral_vector α.property
    let u : C.integralDual := ⟨x, hi⟩
    have h : (0 : ℝ) < C.pairing α u ∧ (C.pairing α u : ℝ) ≤ C.row.R.card := by
      rw [C.pairing_cast]
      exact ⟨hlo, hhi⟩
    have h' : 0 < C.pairing α u ∧ C.pairing α u ≤ (C.row.R.card : ℤ) := by exact_mod_cast h
    refine ⟨u, ?_⟩
    change (C.pairing α u : ZMod p) ≠ 0
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    exact (Int.le_of_dvd h'.1 hd).not_gt (h'.2.trans_lt (by exact_mod_cast hp))
  have hc : (Finset.univ : Finset C.characters).card < p := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact Finset.card_erase_le.trans_lt (Finset.card_image_le.trans_lt hp)
  obtain ⟨u, hu⟩ := exists_avoid_kernels f hf _ hc
  refine ⟨u, fun α => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hu α (Finset.mem_univ _)

variable [Fintype I]

/-- Realize an integral functional on the restricted characters in torus
coordinates up to a common nonzero integer factor. -/
theorem exists_integer_coordinates (u : C.integralDual) :
    ∃ (w : I → ℤ) (d : ℤ), d ≠ 0 ∧ ∀ α : C.characters,
      ∑ i, α.val i * w i = d * C.pairing α u := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hfix (m : ℤ) : φ (m : ℝ) = m := by
    rw [← zsmul_one m, map_zsmul, hφ, zsmul_one]
  let q (i : I) := φ ⟪C.vector (Pi.single i 1), (u : E)⟫
  have hq (α : C.characters) : ∑ i, (α.val i : ℚ) * q i = (C.pairing α u : ℚ) := by
    have hdecomp : (fun i => (α.val i : ℝ)) = ∑ i, (α.val i : ℝ) • (Pi.single i 1 : I → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hfix, C.pairing_cast, vec, hdecomp, map_sum, sum_inner, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, real_inner_smul_left, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ q
  choose w hw using hd
  refine ⟨w, d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
  intro α
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_mul, ← hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (w i : ℚ) = (d.val : ℚ) * q i := by
    simpa only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] using hw i
  rw [Int.cast_mul, hi, mul_left_comm]

/-- A single direction whose character values are nonzero of equal
`p`-adic order. The common factor need not be a unit at `p`. -/
theorem exists_direction {p : ℕ} [Fact p.Prime] (hp : C.row.R.card < p) :
    ∃ (w : I → ℤ) (d : ℤ), d ≠ 0 ∧ ∀ α ∈ C.characters, ∃ m : ℤ,
      ¬ (p : ℤ) ∣ m ∧ ∑ i, α i * w i = d * m := by
  obtain ⟨u, hu⟩ := C.exists_regular_mod hp
  obtain ⟨w, d, hd, hw⟩ := C.exists_integer_coordinates u
  exact ⟨w, d, hd, fun α hα =>
    ⟨C.pairing ⟨α, hα⟩ u, hu ⟨α, hα⟩, hw ⟨α, hα⟩⟩⟩

end Langlands.Endoscopy.Weighted.LeviRootCoordinates
