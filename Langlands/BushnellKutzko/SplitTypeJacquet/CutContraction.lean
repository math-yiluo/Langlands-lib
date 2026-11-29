import Langlands.BushnellKutzko.SplitTypeJacquet.HeckeSupport
import Langlands.BushnellKutzko.IdempotentIwahoriFactorization
import Langlands.BushnellKutzko.PositiveDepthNonmaximalTypeJacquetReduction

/-! # The contraction `c ε + (1 - ε)` for a unit `c` commuting with an idempotent

The unit acts by `c` on the summand of `ε` and by the identity on its complement.
Conjugation scales the unipotent corners and preserves the Iwahori factors under
the stated hypotheses on the order.
-/

noncomputable section

open ValuativeRel Langlands.BushnellKutzko.BlockIdempotent

namespace Langlands.BushnellKutzko.SplitTypeJacquet

section Ring

variable {A : Type*} [Ring A] {e : A} (he : IsIdempotentElem e)

include he in
theorem cut_mul_cut {a b : A} (hb : b * e = e * b) :
    (a * e + (1 - e)) * (b * e + (1 - e)) = a * b * e + (1 - e) := by
  have h : (a * e + (1 - e)) * (b * e + (1 - e)) =
      a * (e * b) * e + a * e - a * (e * e) + b * e - e * b * e + 1 - e - e + e * e := by
    noncomm_ring
  rw [h, ← hb, he.eq]
  simp only [mul_assoc, he.eq]
  noncomm_ring

theorem inv_mul_comm_of_mul_comm (c : Aˣ) (hc : (c : A) * e = e * c) :
    ((c⁻¹ : Aˣ) : A) * e = e * ((c⁻¹ : Aˣ) : A) := by
  calc ((c⁻¹ : Aˣ) : A) * e = ((c⁻¹ : Aˣ) : A) * (e * c) * ((c⁻¹ : Aˣ) : A) := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    _ = ((c⁻¹ : Aˣ) : A) * (c * e) * ((c⁻¹ : Aˣ) : A) := by rw [hc]
    _ = e * ((c⁻¹ : Aˣ) : A) := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The unit `c e + (1 - e)` for a unit `c` commuting with an idempotent `e`, with inverse
`c⁻¹ e + (1 - e)`. -/
def cutUnit (c : Aˣ) (hc : (c : A) * e = e * c) : Aˣ where
  val := c * e + (1 - e)
  inv := ((c⁻¹ : Aˣ) : A) * e + (1 - e)
  val_inv := by
    rw [cut_mul_cut he (inv_mul_comm_of_mul_comm c hc), Units.mul_inv, one_mul]
    abel
  inv_val := by
    rw [cut_mul_cut he hc, Units.inv_mul, one_mul]
    abel

theorem val_cutUnit (c : Aˣ) (hc : (c : A) * e = e * c) :
    (cutUnit he c hc : A) = c * e + (1 - e) := rfl

theorem val_cutUnit_inv (c : Aˣ) (hc : (c : A) * e = e * c) :
    ((cutUnit he c hc)⁻¹ : Aˣ) = ((c⁻¹ : Aˣ) : A) * e + (1 - e) := rfl

/-- `cutUnit` commutes with `e`. -/
theorem cutUnit_mem_leviGroup (c : Aˣ) (hc : (c : A) * e = e * c) :
    cutUnit he c hc ∈ leviGroup e := by
  rw [mem_leviGroup, val_cutUnit]
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  have h2 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rw [add_mul, mul_add, h1, h2, mul_assoc, he.eq, ← mul_assoc, ← hc, mul_assoc, he.eq]

/-- On an upper corner `y` (`y e = 0`, `e y = y`), conjugation by `cutUnit` multiplies by `c` on
the left. -/
theorem cutUnit_conj_upper (c : Aˣ) (hc : (c : A) * e = e * c) {y : A} (hye : y * e = 0)
    (hey : e * y = y) :
    (cutUnit he c hc : A) * y * ((cutUnit he c hc)⁻¹ : Aˣ) = c * y := by
  have hci := inv_mul_comm_of_mul_comm c hc
  rw [val_cutUnit, val_cutUnit_inv]
  have h1 : (c * e + (1 - e)) * y = c * y := by
    rw [add_mul, mul_assoc, hey, sub_mul, one_mul, hey, sub_self, add_zero]
  have h2 : y * (((c⁻¹ : Aˣ) : A) * e + (1 - e)) = y := by
    rw [mul_add, hci, ← mul_assoc, mul_assoc y e, ← mul_assoc, hye, zero_mul, mul_sub, mul_one,
      hye, sub_zero, zero_add]
  rw [h1, mul_assoc, h2]

/-- On an upper corner, conjugation by the inverse of `cutUnit` multiplies by `c⁻¹`. -/
theorem cutUnit_inv_conj_upper (c : Aˣ) (hc : (c : A) * e = e * c) {y : A} (hye : y * e = 0)
    (hey : e * y = y) :
    (((cutUnit he c hc)⁻¹ : Aˣ) : A) * y * (cutUnit he c hc : A) = ((c⁻¹ : Aˣ) : A) * y := by
  have h1 : (((c⁻¹ : Aˣ) : A) * e + (1 - e)) * y = ((c⁻¹ : Aˣ) : A) * y := by
    rw [add_mul, mul_assoc, hey, sub_mul, one_mul, hey, sub_self, add_zero]
  have h2 : y * ((c : A) * e + (1 - e)) = y := by
    rw [mul_add, hc, ← mul_assoc, mul_assoc y e, ← mul_assoc, hye, zero_mul, mul_sub, mul_one,
      hye, sub_zero, zero_add]
  rw [val_cutUnit, val_cutUnit_inv, h1, mul_assoc, h2]

/-- On a lower corner `x` (`x e = x`, `e x = 0`), conjugation by the inverse of `cutUnit`
multiplies by `c` on the right. -/
theorem cutUnit_inv_conj_lower (c : Aˣ) (hc : (c : A) * e = e * c) {x : A} (hxe : x * e = x)
    (hex : e * x = 0) :
    (((cutUnit he c hc)⁻¹ : Aˣ) : A) * x * (cutUnit he c hc : A) = x * c := by
  have h1 : (((c⁻¹ : Aˣ) : A) * e + (1 - e)) * x = x := by
    rw [add_mul, mul_assoc, hex, mul_zero, zero_add, sub_mul, one_mul, hex, sub_zero]
  have h2 : x * ((c : A) * e + (1 - e)) = x * c := by
    rw [mul_add, hc, ← mul_assoc, hxe, mul_sub, mul_one, hxe, sub_self, add_zero]
  rw [val_cutUnit, val_cutUnit_inv, h1, h2]

/-- On a lower corner, conjugation by `cutUnit` multiplies by `c⁻¹` on the right. -/
theorem cutUnit_conj_lower (c : Aˣ) (hc : (c : A) * e = e * c) {x : A} (hxe : x * e = x)
    (hex : e * x = 0) :
    (cutUnit he c hc : A) * x * ((cutUnit he c hc)⁻¹ : Aˣ) = x * ((c⁻¹ : Aˣ) : A) := by
  have hci := inv_mul_comm_of_mul_comm c hc
  have h1 : ((c : A) * e + (1 - e)) * x = x := by
    rw [add_mul, mul_assoc, hex, mul_zero, zero_add, sub_mul, one_mul, hex, sub_zero]
  have h2 : x * (((c⁻¹ : Aˣ) : A) * e + (1 - e)) = x * ((c⁻¹ : Aˣ) : A) := by
    rw [mul_add, hci, ← mul_assoc, hxe, mul_sub, mul_one, hxe, sub_self, add_zero]
  rw [val_cutUnit, val_cutUnit_inv, h1, h2]

/-- On an element commuting with `e`, conjugation by `cutUnit` conjugates the `e`-block by `c`. -/
theorem cutUnit_conj_levi (c : Aˣ) (hc : (c : A) * e = e * c) {x : A} (hx : x * e = e * x) :
    (cutUnit he c hc : A) * x * ((cutUnit he c hc)⁻¹ : Aˣ) =
      e * ((c : A) * x * ((c⁻¹ : Aˣ) : A)) * e + (1 - e) * x * (1 - e) := by
  have hci := inv_mul_comm_of_mul_comm c hc
  rw [val_cutUnit, val_cutUnit_inv]
  have h : ((c : A) * e + (1 - e)) * x * (((c⁻¹ : Aˣ) : A) * e + (1 - e)) =
      (c : A) * (e * x) * ((c⁻¹ : Aˣ) : A) * e + (c : A) * (e * x) - (c : A) * (e * x) * e +
        x * ((c⁻¹ : Aˣ) : A) * e - e * x * ((c⁻¹ : Aˣ) : A) * e + x - x * e - e * x + e * x * e := by
    noncomm_ring
  have h' : e * ((c : A) * x * ((c⁻¹ : Aˣ) : A)) * e + (1 - e) * x * (1 - e) =
      e * (c : A) * x * ((c⁻¹ : Aˣ) : A) * e + x - x * e - e * x + e * x * e := by
    noncomm_ring
  rw [h, h']
  have e1 : (c : A) * (e * x) * e = (c : A) * (e * x) := by
    rw [← hx, mul_assoc, mul_assoc, he.eq]
  have e2 : x * ((c⁻¹ : Aˣ) : A) * e = e * x * ((c⁻¹ : Aˣ) : A) * e := by
    have l : x * ((c⁻¹ : Aˣ) : A) * e = e * x * ((c⁻¹ : Aˣ) : A) := by
      rw [mul_assoc, hci, ← mul_assoc, hx]
    have r : e * x * ((c⁻¹ : Aˣ) : A) * e = e * x * ((c⁻¹ : Aˣ) : A) := by
      rw [mul_assoc (e * x), hci, ← mul_assoc, mul_assoc e x e, hx, ← mul_assoc, he.eq]
    rw [l, r]
  have e3 : (c : A) * (e * x) * ((c⁻¹ : Aˣ) : A) * e = e * (c : A) * x * ((c⁻¹ : Aˣ) : A) * e := by
    rw [← mul_assoc, hc]
  rw [e1, e2, e3]
  abel

/-- On an element commuting with `e`, conjugation by the inverse of `cutUnit` conjugates the
`e`-block by `c⁻¹`. -/
theorem cutUnit_inv_conj_levi (c : Aˣ) (hc : (c : A) * e = e * c) {x : A}
    (hx : x * e = e * x) :
    (((cutUnit he c hc)⁻¹ : Aˣ) : A) * x * (cutUnit he c hc : A) =
      e * (((c⁻¹ : Aˣ) : A) * x * (c : A)) * e + (1 - e) * x * (1 - e) := by
  have hci := inv_mul_comm_of_mul_comm c hc
  have h := cutUnit_conj_levi he c⁻¹ hci hx
  have e1 : cutUnit he c⁻¹ hci = (cutUnit he c hc)⁻¹ := by
    apply Units.ext
    rfl
  rw [e1, inv_inv] at h
  simpa using h

end Ring

section Lattice

variable {F : Type*} [Field F] [ValuativeRel F] {V : Type*} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

variable (L : LatticeChain 𝒪[F] F V) (R : Subalgebra 𝒪[F] (Module.End F V))
  (Jg : Subgroup (Module.End F V)ˣ)
  (hJ : ∀ g : (Module.End F V)ˣ, g ∈ Jg ↔ g ∈ L.unitFiltration 0 ∧ (g : Module.End F V) ∈ R)
  (hRL : ∀ x ∈ R, x ∈ L.order)

include hJ hRL in
/-- **`cutUnit` is a type contraction.** Let `J = U(𝔄) ∩ R` for an `𝔬_F`-subalgebra `R ⊆ 𝔄`, let
`ε ∈ R` be an idempotent whose off-diagonal corners of `𝔄` lie in `𝔓`, and let `c ∈ R` be a unit
commuting with `ε` such that conjugation by `c` and by `c⁻¹` preserves `R`. Then
`ζ = c ε + (1 - ε)` is a type contraction for `J` and the subgroups attached to `ε`. -/
theorem isTypeContraction_cutUnit {ε : A} (he : IsIdempotentElem ε) (heR : ε ∈ R)
    (hoff : ∀ x ∈ L.order,
      ε * x * (1 - ε) ∈ L.endFiltration 1 ∧ (1 - ε) * x * ε ∈ L.endFiltration 1)
    (c : G) (hc : (c : A) * ε = ε * c) (hcR : (c : A) ∈ R)
    (hnorm : ∀ x ∈ R, (c : A) * x * ((c⁻¹ : G) : A) ∈ R ∧ ((c⁻¹ : G) : A) * x * c ∈ R) :
    IsTypeContraction Jg (upperGroup ε) (leviGroup ε) (lowerGroup ε) (cutUnit he c hc) := by
  set ζ := cutUnit he c hc with hζ
  have hζL : ζ ∈ leviGroup ε := cutUnit_mem_leviGroup he c hc
  have hζL' : ζ⁻¹ ∈ leviGroup ε := (leviGroup ε).inv_mem hζL
  have hζc : (ζ : A) * (1 - ε) = (1 - ε) * ζ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hζL]
  have hζc' : ((ζ⁻¹ : G) : A) * (1 - ε) = (1 - ε) * ((ζ⁻¹ : G) : A) := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hζL']
  have hεR' : 1 - ε ∈ R := sub_mem (one_mem _) heR
  -- conjugates of Levi elements of `R` stay in `R`
  have hleviR : ∀ m ∈ leviGroup ε, (m : A) ∈ R →
      ((ζ * m * ζ⁻¹ : G) : A) ∈ R ∧ ((ζ⁻¹ * m * ζ : G) : A) ∈ R := by
    intro m hm hmR
    have hx : (m : A) * ε = ε * m := hm
    constructor
    · rw [Units.val_mul, Units.val_mul, hζ, cutUnit_conj_levi he c hc hx]
      exact add_mem (mul_mem (mul_mem heR (hnorm _ hmR).1) heR)
        (mul_mem (mul_mem hεR' hmR) hεR')
    · rw [Units.val_mul, Units.val_mul, hζ, cutUnit_inv_conj_levi he c hc hx]
      exact add_mem (mul_mem (mul_mem heR (hnorm _ hmR).2) heR)
        (mul_mem (mul_mem hεR' hmR) hεR')
  have hJR : ∀ g ∈ Jg, (g : A) ∈ R := fun g hg => ((hJ g).mp hg).2
  have hmemJ : ∀ g : G, (g : A) ∈ R → ((g⁻¹ : G) : A) ∈ R → g ∈ Jg := fun g h1 h2 =>
    (hJ g).mpr ⟨L.mem_unitFiltration_zero.mpr ⟨hRL _ h1, hRL _ h2⟩, h1⟩
  refine ⟨fun j hj => exists_factor L R Jg hJ hRL he heR hoff j hj, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m ⟨hmJ, hmL⟩
    have hmJ' := Jg.inv_mem hmJ
    have hmL' := (leviGroup ε).inv_mem hmL
    refine ⟨⟨hmemJ _ (hleviR m hmL (hJR m hmJ)).1 ?_, ?_⟩,
      ⟨hmemJ _ (hleviR m hmL (hJR m hmJ)).2 ?_, ?_⟩⟩
    · have e1 : (ζ * m * ζ⁻¹)⁻¹ = ζ * m⁻¹ * ζ⁻¹ := by group
      rw [e1]
      exact (hleviR _ hmL' (hJR _ hmJ')).1
    · exact (leviGroup ε).mul_mem ((leviGroup ε).mul_mem hζL hmL) hζL'
    · have e1 : (ζ⁻¹ * m * ζ)⁻¹ = ζ⁻¹ * m⁻¹ * ζ := by group
      rw [e1]
      exact (hleviR _ hmL' (hJR _ hmJ')).2
    · exact (leviGroup ε).mul_mem ((leviGroup ε).mul_mem hζL' hmL) hζL
  · intro x hx
    have h := PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm
      (z := ζ⁻¹) (e := ε) hζL' hx
    rwa [inv_inv] at h
  · rintro u ⟨huJ, huU⟩
    have hU := PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm (e := ε) hζL huU
    refine ⟨mem_of_mem_upperGroup L R Jg hJ hRL hU ?_, hU⟩
    obtain ⟨h1, h2⟩ := sub_one_eq_of_mem_upperGroup huU
    have e1 : ((ζ * u * ζ⁻¹ : G) : A) - 1 = (ζ : A) * ((u : A) - 1) * ((ζ⁻¹ : G) : A) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e1, hζ, cutUnit_conj_upper he c hc h2 h1.symm]
    exact mul_mem hcR (sub_mem (hJR u huJ) (one_mem _))
  · intro l hl
    exact PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm (e := 1 - ε) hζc hl
  · rintro l ⟨hlJ, hlU⟩
    have hU : ζ⁻¹ * l * ζ ∈ lowerGroup ε := by
      have h := PositiveDepthNonmaximalReduction.conj_mem_upperGroup_of_comm
        (z := ζ⁻¹) (e := 1 - ε) hζc' hlU
      rwa [inv_inv] at h
    refine ⟨mem_of_mem_upperGroup L R Jg hJ hRL hU ?_, hU⟩
    obtain ⟨h1, h2⟩ := sub_one_eq_of_mem_upperGroup hlU
    have hxe : ((l : A) - 1) * ε = (l : A) - 1 := by
      have := h2
      rw [mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    have hex : ε * ((l : A) - 1) = 0 := by
      rw [h1, ← mul_assoc, mul_one_sub_eq_zero he, zero_mul]
    have e1 : ((ζ⁻¹ * l * ζ : G) : A) - 1 = ((ζ⁻¹ : G) : A) * ((l : A) - 1) * (ζ : A) := by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]
    rw [e1, hζ, cutUnit_inv_conj_lower he c hc hxe hex]
    exact mul_mem (sub_mem (hJR l hlJ) (one_mem _)) hcR

end Lattice

end Langlands.BushnellKutzko.SplitTypeJacquet
