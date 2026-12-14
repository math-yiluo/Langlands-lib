import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayFixedLift
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Group.Pi.Units

/-! # Rational representatives of local square classes in the fixed field -/

noncomputable section

open scoped TensorProduct NumberField Topology
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped FiniteExtension

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

private theorem nearby_squares {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [CharZero F] (a : F) (ha : a ≠ 0) :
    ∀ᶠ y in 𝓝 a, ∃ z : F, z ≠ 0 ∧ y = a * z * z := by
  have h := (hasStrictDerivAt_pow 2 (1 : F)).const_mul a
  have e := h.map_nhds_eq (by simp [ha])
  simp only [one_pow, mul_one] at e
  rw [← e, eventually_map]
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : F) ≠ 0)] with z hz
  exact ⟨z, hz, by rw [sq, mul_assoc]⟩

variable {T : Type} [Field T] [NumberField T] (v : Langlands.Global.FinitePlace ℚ)
local notation "F" => FiniteCompletion ℚ v

private theorem nearby_pi (a : ∀ q : FinitePlacesAbove T v, FiniteCompletion T q.1)
    (ha : ∀ q, a q ≠ 0) :
    ∀ᶠ y in 𝓝 a, ∀ q, ∃ z : FiniteCompletion T q.1, z ≠ 0 ∧ y q = a q * z * z := by
  rw [eventually_all]
  intro q
  let := Valued.toNontriviallyNormedField (FiniteCompletion T q.1) (WithZero (Multiplicative ℤ))
  let : CharZero (FiniteCompletion T q.1) := Algebra.charZero_of_charZero T _
  exact (continuous_apply q).continuousAt.eventually (nearby_squares (a q) (ha q))

/-- Weak approximation produces a single element of the number field
representing all the square classes over the chosen rational place. -/
theorem exists_local_square (a : (F ⊗[ℚ] T)ˣ) :
    ∃ (b : Tˣ) (z : (F ⊗[ℚ] T)ˣ), (1 : F) ⊗ₜ[ℚ] b.val = a.val * z.val * z.val := by
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := T) v) ((completedTensorComparison ℚ T).1 v)
  have hau := a.isUnit.map e
  have hne (q : FinitePlacesAbove T v) : e a.val q ≠ 0 := (Pi.isUnit_iff.mp hau q).ne_zero
  obtain ⟨b, hb⟩ := (denseRange_finiteAbove (L := T) v).mem_nhds (nearby_pi v (e a.val) hne)
  change ∀ q : FinitePlacesAbove T v, ∃ z : FiniteCompletion T q.1,
    z ≠ 0 ∧ algebraMap T _ b = e a.val q * z * z at hb
  choose z hz h using hb
  have hzu : IsUnit z := Pi.isUnit_iff.mpr fun q => isUnit_iff_ne_zero.mpr (hz q)
  have hb0 : b ≠ 0 := by
    intro h0
    let q := placeAbove T v
    exact mul_ne_zero (mul_ne_zero (hne q) (hz q)) (hz q) ((h q).symm.trans (by rw [h0, map_zero]))
  refine ⟨Units.mk0 b hb0, Units.map e.symm.toMonoidHom hzu.unit, e.injective ?_⟩
  change e ((1 : F) ⊗ₜ[ℚ] b) = e (a.val * e.symm z * e.symm z)
  rw [map_mul, map_mul, e.apply_symm_apply]
  exact funext fun q => (finiteTensorMap_one_tmul v b q).trans (h q)

/-- A rational representative together with a square root of the local ratio. -/
def localSquare (a : (F ⊗[ℚ] T)ˣ) :
    {bz : Tˣ × (F ⊗[ℚ] T)ˣ // (1 : F) ⊗ₜ[ℚ] bz.1.val = a.val * bz.2.val * bz.2.val} :=
  let h := exists_local_square v a
  ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualAway
