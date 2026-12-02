import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The scalar–unitary product and rational squares -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

section Scalars

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (σ : AlgebraInvolution R A)

/-- The central scalar `a` is a similitude of multiplier `a²`. -/
def scalarSimilitude : Rˣ →* σ.similitudes where
  toFun a := ⟨(scalarUnits a, a ^ 2), by
    rw [σ.mem_similitudes_iff]
    change algebraMap R A a * σ (algebraMap R A a) = algebraMap R A (↑(a ^ 2) : R)
    simp [pow_two]⟩
  map_one' := Subtype.ext (Prod.ext (_root_.map_one _) (one_pow _))
  map_mul' a b := Subtype.ext (Prod.ext (_root_.map_mul _ _ _) (mul_pow _ _ _))

@[simp] theorem multiplier_scalarSimilitude (a : Rˣ) :
    σ.multiplier (σ.scalarSimilitude a) = a ^ 2 := rfl

/-- Scalars commute with all actual similitudes. -/
theorem scalarSimilitude_commute (a : Rˣ) (g : σ.similitudes) :
    Commute (σ.scalarSimilitude a) g := by
  apply Subtype.ext
  exact Prod.ext (scalarUnits_commute a g.1.1).eq (mul_comm _ _)

/-- Multiplication of the scalar group and the multiplier-one group. -/
def scalarUnitaryProduct : Rˣ × σ.unitary →* σ.similitudes where
  toFun x := σ.scalarSimilitude x.1 * σ.unitaryInclusion x.2
  map_one' := by simp
  map_mul' x y := by
    change σ.scalarSimilitude (x.1 * y.1) * σ.unitaryInclusion (x.2 * y.2) = _
    rw [_root_.map_mul, _root_.map_mul]
    exact ((σ.scalarSimilitude_commute y.1 (σ.unitaryInclusion x.2)).symm.mul_mul_mul_comm
      (σ.scalarSimilitude x.1) (σ.unitaryInclusion y.2)).symm

/-- The kernel of the scalar–unitary product is given by the square-one scalars,
with the unitary coordinate determined by the scalar. -/
theorem mem_scalarUnitaryProduct_ker_iff (a : Rˣ) (u : σ.unitary) :
    (a, u) ∈ σ.scalarUnitaryProduct.ker ↔ a ^ 2 = 1 ∧ u.1 = (scalarUnits (A := A) a)⁻¹ := by
  change σ.scalarSimilitude a * σ.unitaryInclusion u = 1 ↔ _
  constructor
  · intro h
    have hm := congrArg σ.multiplier h
    have hu := congrArg σ.underlyingUnit h
    change a ^ 2 * 1 = 1 at hm
    change scalarUnits a * u.1 = 1 at hu
    exact ⟨by simpa only [mul_one] using hm, eq_inv_of_mul_eq_one_right hu⟩
  · rintro ⟨ha, hu⟩
    apply Subtype.ext
    apply Prod.ext
    · change scalarUnits a * u.1 = 1
      rw [hu, mul_inv_cancel]
    · change a ^ 2 * 1 = 1
      rw [ha, mul_one]

/-- The scalar–unitary product consists exactly of the similitudes with square
multiplier. An actual square root of the multiplier gives the scalar factor. -/
theorem mem_scalarUnitaryProduct_range_iff (g : σ.similitudes) :
    g ∈ σ.scalarUnitaryProduct.range ↔ IsSquare (σ.multiplier g) := by
  constructor
  · rintro ⟨⟨a, u⟩, rfl⟩
    refine ⟨a, ?_⟩
    change a ^ 2 * 1 = a * a
    rw [mul_one, pow_two]
  · rintro ⟨a, ha⟩
    let x := (σ.scalarSimilitude a)⁻¹ * g
    have hx : x ∈ σ.multiplier.ker := by
      change σ.multiplier ((σ.scalarSimilitude a)⁻¹ * g) = 1
      rw [_root_.map_mul, map_inv, multiplier_scalarSimilitude, ha, pow_two, inv_mul_cancel]
    let u := σ.unitaryEquivKernel.symm ⟨x, hx⟩
    have he : σ.unitaryInclusion u = x := congrArg Subtype.val
      (σ.unitaryEquivKernel.apply_symm_apply ⟨x, hx⟩)
    refine ⟨(a, u), ?_⟩
    change σ.scalarSimilitude a * σ.unitaryInclusion u = g
    rw [he, ← mul_assoc, mul_inv_cancel, one_mul]

end Scalars

section Rational

open Langlands.Global

/-- A rational number that is a square in the real and all finite completions
of `ℚ` is a square in `ℚ`. -/
theorem rational_isSquare_of_local {a : ℚ} (hℝ : IsSquare (a : ℝ))
    (hfin : ∀ v : FinitePlace ℚ, IsSquare (algebraMap ℚ (FiniteCompletion ℚ v) a)) :
    IsSquare a := by
  rw [Rat.isSquare_iff_even_factorization]
  refine ⟨?_, fun p hp => ?_⟩
  · exact_mod_cast hℝ.nonneg
  · let : Fact p.Prime := ⟨hp⟩
    let v := rationalPrimePlace p
    have hv : Rat.HeightOneSpectrum.primesEquiv v = ⟨p, hp⟩ := Equiv.apply_symm_apply _ _
    let q := Rat.HeightOneSpectrum.primesEquiv v
    let : Fact q.1.Prime := ⟨q.2⟩
    let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
    have h : IsSquare (a : Padic q.1) := by
      have he := (hfin v).map e.toRingHom
      change IsSquare ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)
        (algebraMap ℚ (FiniteCompletion ℚ v) a)) at he
      have hcast : algebraMap ℚ (FiniteCompletion ℚ v) a = (a : FiniteCompletion ℚ v) := by
        simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ (FiniteCompletion ℚ v)) a
      rw [hcast] at he
      change IsSquare (e.toRingHom (a : FiniteCompletion ℚ v)) at he
      simpa only [map_ratCast] using he
    obtain ⟨b, hb⟩ := h
    have hparity : Even (padicValRat q.1 a) := by
      refine ⟨Padic.valuation b, ?_⟩
      rw [← Padic.valuation_ratCast, hb, ← pow_two, Padic.valuation_pow, Nat.cast_ofNat, two_mul]
    change Even (padicValRat (Rat.HeightOneSpectrum.primesEquiv v).1 a) at hparity
    simpa only [hv] using hparity

variable {A : Type*} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- If a rational similitude belongs to the scalar–unitary product at every completion,
then it belongs to that product over `ℚ`. -/
theorem mem_scalarUnitaryProduct_range_of_local (g : σ.similitudes)
    (hℝ : σ.diagonalPoints ℝ g ∈ (σ.baseChange ℝ).scalarUnitaryProduct.range)
    (hfin : ∀ v : FinitePlace ℚ, σ.diagonalPoints (FiniteCompletion ℚ v) g ∈
      (σ.baseChange (FiniteCompletion ℚ v)).scalarUnitaryProduct.range) :
    g ∈ σ.scalarUnitaryProduct.range := by
  rw [σ.mem_scalarUnitaryProduct_range_iff]
  have hs (S : Type) [Field S] [Algebra ℚ S]
      (h : σ.diagonalPoints S g ∈ (σ.baseChange S).scalarUnitaryProduct.range) :
      IsSquare (algebraMap ℚ S (σ.multiplier g : ℚ)) := by
    have he := ((σ.baseChange S).mem_scalarUnitaryProduct_range_iff _).1 h
    change IsSquare (Points.multiplier σ S (σ.diagonalPoints S g)) at he
    rw [diagonalPoints_multiplier] at he
    exact he.map (Units.coeHom S)
  obtain ⟨a, ha⟩ := rational_isSquare_of_local (hs ℝ hℝ)
    (fun v => hs (FiniteCompletion ℚ v) (hfin v))
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact (σ.multiplier g).ne_zero ha
  exact ⟨Units.mk0 a ha0, Units.ext ha⟩

/-- The diagonal rational points in the real and finite adelic scalar–unitary
product are exactly the rational scalar–unitary product. -/
theorem mem_scalarUnitaryProduct_range_iff_adeles (g : σ.similitudes) :
    g ∈ σ.scalarUnitaryProduct.range ↔
      σ.diagonalPoints ℝ g ∈ (σ.baseChange ℝ).scalarUnitaryProduct.range ∧
      σ.finiteAdelicDiagonal g ∈ (σ.baseChange (FiniteAdeles ℚ)).scalarUnitaryProduct.range := by
  constructor
  · intro h
    have hs := (σ.mem_scalarUnitaryProduct_range_iff g).mp h
    have hS (S : Type) [CommRing S] [Algebra ℚ S] :
        σ.diagonalPoints S g ∈ (σ.baseChange S).scalarUnitaryProduct.range := by
      refine ((σ.baseChange S).mem_scalarUnitaryProduct_range_iff _).mpr ?_
      change IsSquare (Points.multiplier σ S (σ.diagonalPoints S g))
      rw [diagonalPoints_multiplier]
      exact hs.map (Units.map _)
    exact ⟨hS ℝ, hS (FiniteAdeles ℚ)⟩
  · rintro ⟨hℝ, hfin⟩
    refine σ.mem_scalarUnitaryProduct_range_of_local g hℝ fun v => ?_
    have hs := ((σ.baseChange (FiniteAdeles ℚ)).mem_scalarUnitaryProduct_range_iff _).mp hfin
    change IsSquare (Points.multiplier σ _ (σ.diagonalPoints (FiniteAdeles ℚ) g)) at hs
    rw [diagonalPoints_multiplier] at hs
    refine ((σ.baseChange (FiniteCompletion ℚ v)).mem_scalarUnitaryProduct_range_iff _).mpr ?_
    change IsSquare (Points.multiplier σ _ (σ.diagonalPoints (FiniteCompletion ℚ v) g))
    rw [diagonalPoints_multiplier]
    have h := hs.map (Units.map (finiteEvaluation v).toMonoidHom)
    convert h using 1
    apply Units.ext
    exact ((finiteEvaluation v).commutes (σ.multiplier g : ℚ)).symm

end Rational

end Langlands.Shimura.AlgebraInvolution
