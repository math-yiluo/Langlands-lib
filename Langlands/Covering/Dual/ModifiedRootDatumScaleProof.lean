import Langlands.Covering.Dual.CoverDualInstances

/-! # The scale criterion for the modified root datum

If the congruence lattice `Y_{Q,n}` consists of the `n`-fold multiples of `Y` and `n` is prime to
`Q(αᵢ∨)` at every root index, then `y ↦ n y` identifies the root datum `P` with the modified
root datum of degree `n` (`modifiedRootDatumScale`, the proof of
`ModifiedRootDatumScaleStatement`).
-/

noncomputable section

universe u

open Module
open Langlands.Covering.BrylinskiDeligne

namespace Langlands.Covering.Dual

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable (P : RootDatum ι X Y) (Q : QuadraticForm ℤ Y) (n : ℕ)

/-- If `gcd(n, Q(αᵢ∨)) = 1`, the coroot scale `nᵢ = n / gcd(n, Q(αᵢ∨))` is `n`. -/
theorem corootScale_eq_of_gcd_eq_one (i : ι) (h : Int.gcd n (Q (P.coroot i)) = 1) :
    corootScale P Q n i = n := by
  rw [corootScale, h, Nat.cast_one, Int.ediv_one]

/-- Multiplication by `n`, as a linear map from `Y` to the congruence lattice `Y_{Q,n}`. -/
def smulCongruenceLattice : Y →ₗ[ℤ] congruenceLattice Q.polarBilin n :=
  (LinearMap.lsmul ℤ Y (n : ℤ)).codRestrict _ (smul_mem_congruenceLattice Q.polarBilin n)

@[simp] theorem coe_smulCongruenceLattice (y : Y) :
    (smulCongruenceLattice Q n y : Y) = (n : ℤ) • y :=
  rfl

include P in
/-- Multiplication by `n > 0` from `Y` to `Y_{Q,n}` is injective, since the cocharacter module of
a root datum with finitely generated cocharacters is free. -/
theorem smulCongruenceLattice_injective [Module.Finite ℤ Y] (hn : 0 < n) :
    Function.Injective (smulCongruenceLattice Q n) := by
  have := free_of_rootDatum P
  intro y z h
  exact LinearMap.lsmul_injective (Int.natCast_ne_zero.mpr hn.ne')
    (congrArg Subtype.val h :)

/-- When every element of `Y_{Q,n}` is `n` times an element of `Y`, multiplication by `n` is a
linear equivalence `Y ≃ Y_{Q,n}`. -/
def smulCongruenceLatticeEquiv [Module.Finite ℤ Y] (hn : 0 < n)
    (hY : ∀ y ∈ congruenceLattice Q.polarBilin n, ∃ z : Y, y = (n : ℤ) • z) :
    Y ≃ₗ[ℤ] congruenceLattice Q.polarBilin n :=
  LinearEquiv.ofBijective (smulCongruenceLattice Q n)
    ⟨smulCongruenceLattice_injective P Q n hn, fun y => by
      obtain ⟨z, hz⟩ := hY y y.property
      exact ⟨z, Subtype.ext hz.symm⟩⟩

@[simp] theorem coe_smulCongruenceLatticeEquiv_apply [Module.Finite ℤ Y] (hn : 0 < n)
    (hY : ∀ y ∈ congruenceLattice Q.polarBilin n, ∃ z : Y, y = (n : ℤ) • z) (y : Y) :
    (smulCongruenceLatticeEquiv P Q n hn hY y : Y) = (n : ℤ) • y :=
  rfl

/-- `n` times the cocharacter `e⁻¹ y` is `y`, for `e` multiplication by `n`. -/
theorem smul_smulCongruenceLatticeEquiv_symm_apply [Module.Finite ℤ Y] (hn : 0 < n)
    (hY : ∀ y ∈ congruenceLattice Q.polarBilin n, ∃ z : Y, y = (n : ℤ) • z)
    (y : congruenceLattice Q.polarBilin n) :
    (n : ℤ) • (smulCongruenceLatticeEquiv P Q n hn hY).symm y = (y : Y) := by
  rw [← coe_smulCongruenceLatticeEquiv_apply P Q n hn hY, LinearEquiv.apply_symm_apply]

variable [Module.Finite ℤ Y] (hn : 0 < n)
  (hQ : ∀ (i : ι) (y : Y), Q (P.coreflection i y) = Q y)
  (hY : ∀ y ∈ congruenceLattice Q.polarBilin n, ∃ z : Y, y = (n : ℤ) • z)
  (hgcd : ∀ i : ι, Int.gcd n (Q (P.coroot i)) = 1)

include hY hgcd in
/-- Under the scale hypotheses the modified coroot `nᵢ αᵢ∨ = n αᵢ∨` is the image of `αᵢ∨` under
multiplication by `n`. -/
theorem modifiedCoroot_eq_smulCongruenceLatticeEquiv (i : ι) :
    modifiedCoroot P Q n hn hQ i = smulCongruenceLatticeEquiv P Q n hn hY (P.coroot i) := by
  apply Subtype.ext
  rw [coe_modifiedCoroot, coe_smulCongruenceLatticeEquiv_apply,
    corootScale_eq_of_gcd_eq_one P Q n i (hgcd i)]

include hY hgcd in
/-- Under the scale hypotheses the modified root `αᵢ / nᵢ = αᵢ / n` takes the value
`⟨αᵢ, y / n⟩` at `y ∈ Y_{Q,n}`. -/
theorem modifiedRoot_apply_eq_root'_smulCongruenceLatticeEquiv_symm (i : ι)
    (y : congruenceLattice Q.polarBilin n) :
    modifiedRoot P Q n hn hQ i y =
      P.root' i ((smulCongruenceLatticeEquiv P Q n hn hY).symm y) := by
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne')
  have h := corootScale_mul_modifiedRoot_apply P Q n hn hQ i y
  rw [corootScale_eq_of_gcd_eq_one P Q n i (hgcd i)] at h
  rw [h, ← smul_eq_mul, ← map_zsmul, smul_smulCongruenceLatticeEquiv_symm_apply]

variable [Finite ι] [P.IsReduced]

include hY hgcd in
/-- The equivalence of `P` with the modified root datum of degree `n` under the scale
hypotheses: identity on indices, weight map `x ↦ (y ↦ ⟨x, y / n⟩)` from `X` to the integral dual
of `Y_{Q,n}`, and coweight map `y ↦ y / n` from `Y_{Q,n}` to `Y`. -/
def modifiedRootDatumScaleEquiv : RootPairing.Equiv P (modifiedRootDatum P Q n hn hQ) where
  weightMap := (P.toPerfPair.trans (smulCongruenceLatticeEquiv P Q n hn hY).symm.dualMap)
  coweightMap := (smulCongruenceLatticeEquiv P Q n hn hY).symm
  indexEquiv := Equiv.refl ι
  weight_coweight_transpose := by
    ext y x
    rfl
  root_weightMap := by
    funext i
    ext y
    exact (modifiedRoot_apply_eq_root'_smulCongruenceLatticeEquiv_symm P Q n hn hQ hY hgcd i
      y).symm
  coroot_coweightMap := by
    funext i
    simp only [Function.comp_apply, modifiedRootDatum_coroot, Equiv.refl_symm, Equiv.refl_apply,
      modifiedCoroot_eq_smulCongruenceLatticeEquiv P Q n hn hQ hY hgcd]
    exact (smulCongruenceLatticeEquiv P Q n hn hY).symm_apply_apply _
  bijective_weightMap :=
    (P.toPerfPair.trans (smulCongruenceLatticeEquiv P Q n hn hY).symm.dualMap).bijective
  bijective_coweightMap := (smulCongruenceLatticeEquiv P Q n hn hY).symm.bijective

theorem modifiedRootDatumScaleEquiv_indexEquiv (i : ι) :
    (modifiedRootDatumScaleEquiv P Q n hn hQ hY hgcd).indexEquiv i = i :=
  rfl

theorem modifiedRootDatumScaleEquiv_coweightEquiv_symm_apply (y : Y) :
    ((modifiedRootDatumScaleEquiv P Q n hn hQ hY hgcd).coweightEquiv.symm y :
      congruenceLattice Q.polarBilin n) = smulCongruenceLatticeEquiv P Q n hn hY y := by
  rw [LinearEquiv.symm_apply_eq]
  exact ((smulCongruenceLatticeEquiv P Q n hn hY).symm_apply_apply y).symm

/-- **The scale criterion.** If every element of `Y_{Q,n}` is `n` times an element of `Y` and
`gcd(n, Q(αᵢ∨)) = 1` at every root index, the modified root datum of degree `n` is equivalent to
`P` by an equivalence that is the identity on indices and whose inverse coweight equivalence is
`y ↦ n y`. -/
theorem modifiedRootDatumScale : ModifiedRootDatumScaleStatement.{u} := by
  intro ι X Y _ _ _ _ P _ Q n hn hQ hY hgcd
  refine ⟨modifiedRootDatumScaleEquiv P Q n hn hQ hY hgcd,
    modifiedRootDatumScaleEquiv_indexEquiv P Q n hn hQ hY hgcd, fun y => ?_⟩
  rw [modifiedRootDatumScaleEquiv_coweightEquiv_symm_apply, coe_smulCongruenceLatticeEquiv_apply]

end Langlands.Covering.Dual
