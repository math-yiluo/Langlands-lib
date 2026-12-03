import Langlands.AbelianScheme.Tate.FullTwistBasis
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The exponential basis of the complex Tate twist -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TateTwist.Divisibility

open Global
open Langlands.GroupScheme.Tate (Index fullReduction)

local notation "ZR" => ProfiniteIntegerRing
local notation "P" => (fun _ : ℕ => True)

/-- The value of the compatible exponential generator on the complex field. -/
def complexExponentialRoot (ε : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / n)

theorem isPrimitiveRoot_complexExponentialRoot (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (complexExponentialRoot ε n) n := by
  have hcop : IsCoprime ε (n : ℤ) := by
    rcases hε with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨-1, 0, by simp⟩
  simpa only [complexExponentialRoot, mul_div_assoc] using
    Complex.isPrimitiveRoot_exp_of_isCoprime ε n hn.ne' hcop

private def complexRootAt (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : Index P) : Level ℂ n.val :=
  letI : NeZero n.val := ⟨n.property.1.ne'⟩
  Additive.ofMul (isPrimitiveRoot_complexExponentialRoot ε hε n.property.1).toRootsOfUnity

@[simp] private theorem complexRootAt_val (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : Index P) :
    (Additive.toMul (complexRootAt ε hε n)).val.val = complexExponentialRoot ε n.val := by
  simp [complexRootAt]

private theorem complexRootAt_transition (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (n m : Index P) (h : n.val ∣ m.val) :
    transition ℂ h (complexRootAt ε hε m) = complexRootAt ε hε n := by
  apply rootsOfUnity.coe_injective
  change ((Additive.toMul (complexRootAt ε hε m)).val ^ (m.val / n.val)).val =
    (Additive.toMul (complexRootAt ε hε n)).val.val
  rw [Units.val_pow_eq_pow_val, complexRootAt_val, complexRootAt_val,
    complexExponentialRoot, ← Complex.exp_nat_mul, complexExponentialRoot]
  have hn : (n.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.property.1.ne'
  have hm : (m.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.property.1.ne'
  have hmn : ((m.val / n.val : ℕ) : ℂ) * (n.val : ℂ) = (m.val : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel h
  congr 1
  let t := 2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ)
  change ((m.val / n.val : ℕ) : ℂ) * (t / (m.val : ℂ)) = t / (n.val : ℂ)
  field_simp
  linear_combination t * hmn

/-- The actual full tower of exponential roots of unity of one sign. -/
def complexExponentialGenerator (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : Full ℂ :=
  ⟨complexRootAt ε hε, complexRootAt_transition ε hε⟩

@[simp] theorem complexExponentialGenerator_value (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (n : Index P) :
    (Additive.toMul (evaluation ℂ P n (complexExponentialGenerator ε hε))).val.val =
      complexExponentialRoot ε n.val :=
  complexRootAt_val ε hε n

private def complexRootCoordinates (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (n : Index P) :
    ZMod n.val ≃ₗ[ZMod n.val] Level ℂ n.val := by
  letI : NeZero n.val := ⟨n.property.1.ne'⟩
  let f := LinearMap.toSpanSingleton (ZMod n.val) (Level ℂ n.val) (complexRootAt ε hε n)
  have hvalue (a : ZMod n.val) :
      (Additive.toMul (f a)).val.val = complexExponentialRoot ε n.val ^ a.val := by
    change (Additive.toMul (a • complexRootAt ε hε n)).val.val = _
    have h := toUnit_zmod_smul ℂ n.val a (complexRootAt ε hε n)
    exact (congrArg (fun u : Additive ℂˣ => (Additive.toMul u).val) h).trans (by
      rw [show (Additive.toMul (a.val • toUnit ℂ n.val (complexRootAt ε hε n))).val =
          ((Additive.toMul (complexRootAt ε hε n)).val ^ a.val).val from rfl,
        Units.val_pow_eq_pow_val, complexRootAt_val])
  let hp := isPrimitiveRoot_complexExponentialRoot ε hε n.property.1
  refine LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro a ha
    have h := hvalue a
    rw [ha] at h
    have hd := hp.dvd_of_pow_eq_one a.val h.symm
    exact (ZMod.natCast_zmod_val a).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
  · intro x
    have hx : (Additive.toMul x).val.val ^ n.val = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg Units.val (Additive.toMul x).property
    obtain ⟨k, hk, h⟩ := hp.eq_pow_of_pow_eq_one hx
    refine ⟨(k : ZMod n.val), rootsOfUnity.coe_injective ?_⟩
    change (Additive.toMul (f (k : ZMod n.val))).val.val = _
    rw [hvalue, ZMod.val_cast_of_lt hk]
    exact h

/-- The coherent exponential roots give an integral basis of the actual
full Tate twist over the actual profinite integers. -/
def complexExponentialIntegralBasis (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ZR ≃ₗ[ZR] Full ℂ := by
  let f := LinearMap.toSpanSingleton ZR (Full ℂ) (complexExponentialGenerator ε hε)
  let b := complexRootCoordinates ε hε
  have h (n : Index P) (z : ZR) :
      evaluation ℂ P n (f z) = b n (fullReduction P n z) := rfl
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro z w he
    apply ResidueLimit.ext
    intro n
    let m : Index P := ⟨n.val, n.property, trivial⟩
    exact (b m).injective ((h m z).symm.trans ((congrArg (evaluation ℂ P m) he).trans (h m w)))
  · intro x
    let z : ZR := ⟨fun n => (b ⟨n.val, n.property, trivial⟩).symm
      (evaluation ℂ P ⟨n.val, n.property, trivial⟩ x), by
        intro n m hnm
        let j : Index P := ⟨n.val, n.property, trivial⟩
        let k : Index P := ⟨m.val, m.property, trivial⟩
        apply (b j).injective
        have he := transition_zmod_smul ℂ hnm ((b k).symm (evaluation ℂ P k x))
          (complexRootAt ε hε k)
        rw [complexRootAt_transition ε hε j k hnm] at he
        change transition ℂ hnm (b k ((b k).symm (evaluation ℂ P k x))) =
          ZMod.castHom hnm _ ((b k).symm (evaluation ℂ P k x)) • complexRootAt ε hε j at he
        rw [LinearEquiv.apply_symm_apply] at he
        exact he.symm.trans ((evaluation_transition ℂ P j k hnm x).trans
          ((b j).apply_symm_apply (evaluation ℂ P j x)).symm)⟩
    refine ⟨z, Subtype.ext (funext fun n => ?_)⟩
    change evaluation ℂ P n (f z) = evaluation ℂ P n x
    rw [h]
    exact (b n).apply_symm_apply _

@[simp] theorem complexExponentialIntegralBasis_one (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    complexExponentialIntegralBasis ε hε 1 = complexExponentialGenerator ε hε := by
  change (1 : ZR) • complexExponentialGenerator ε hε = _
  exact one_smul _ _

end Langlands.TateTwist.Divisibility
