import Langlands.Endoscopy.Weighted.RootOrbitPoints

/-! # Dual coordinates on a symmetric orbit torus -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits.OrbitTorus
open GroupScheme GroupScheme.TorusPointsTensorGalois LocalDuality Multiplicative
open _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [NormedField L] [Field K] [Algebra F L] [Algebra F K]
  {τ : Gal(L/F)} (hτ : Function.Involutive τ) (g : Gauge τ K) (S : OrbitTorus τ K)

local notation "I" => L →ₐ[F] K
local notation "X" => characterLattice (baseChanged F K S.torus)
local notation "Y" => cocharacterLattice (baseChanged F K S.torus)

/-- Integral exponent of an embedding coordinate on a cocharacter. -/
def exponent (hτ : Function.Involutive τ) (i : I) : Y →ₗ[ℤ] ℤ :=
  latticePairing _ (S.chars (generator τ hτ i))

variable [IsSepClosure F K]

include g in
theorem exponent_axis (i j : I) (hi : i ∈ g.pos) (hj : j ∈ g.pos) :
    S.exponent hτ i (S.axis j) = if j = i then 1 else 0 := by
  have hn : j ≠ i.comp τ.toAlgHom := by
    rintro rfl
    exact (g.flip i).mp hj hi
  rw [exponent, pairing_axis, AddEquiv.symm_apply_apply]
  change (if j = i then 1 else 0 : ℤ) - (if j = i.comp τ.toAlgHom then 1 else 0) = _
  rw [ite_eq_right hn, sub_zero]

variable [FiniteDimensional F L]

private theorem sum_axis {M : Type*} [AddCommGroup M] (f : I → M) (j : I) (hj : j ∈ g.pos) :
    (∑ i, if i ∈ g.pos then S.exponent hτ i (S.axis j) • f i else 0) = f j := by
  rw [Fintype.sum_eq_single j]
  · rw [ite_eq_left hj, S.exponent_axis hτ g j j hj hj, ite_eq_left rfl, one_smul]
  · intro i hi
    by_cases h : i ∈ g.pos
    · rw [ite_eq_left h, S.exponent_axis hτ g i j h hj, ite_eq_right (Ne.symm hi), zero_smul]
    · rw [ite_eq_right h]

private theorem expand_chars (χ : X) :
    (∑ i, if i ∈ g.pos then (S.chars.symm χ).val i • S.chars (generator τ hτ i) else 0) = χ := by
  let z := ∑ i, if i ∈ g.pos then (S.chars.symm χ).val i • S.chars (generator τ hτ i) else 0
  have he (j : I) (hj : j ∈ g.pos) : (S.chars.symm z).val j = (S.chars.symm χ).val j := by
    rw [← S.pairing_axis j z]
    change (latticePairing _).flip (S.axis j) z = _
    unfold z
    rw [map_sum]
    refine Eq.trans ?_ (S.sum_axis hτ g (S.chars.symm χ).val j hj)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ g.pos
    · rw [ite_eq_left hi, ite_eq_left hi, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_comm]
      rfl
    · rw [ite_eq_right hi, ite_eq_right hi, map_zero]
  apply S.chars.symm.injective
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ g.pos
  · exact he i hi
  have h := he (i.comp τ.toAlgHom) ((g.flip i).mpr hi)
  rw [(S.chars.symm z).property, (S.chars.symm χ).property] at h
  exact neg_injective h

theorem expand_axis (y : Y) :
    (∑ i, if i ∈ g.pos then S.exponent hτ i y • S.axis i else 0) = y := by
  apply S.split.isPerfPair_latticePairing.bijective_right.injective
  ext χ
  change latticePairing _ χ (∑ i, if i ∈ g.pos then S.exponent hτ i y • S.axis i else 0) =
    (latticePairing _).flip y χ
  conv_rhs => rw [← S.expand_chars hτ g χ]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ g.pos
  · rw [ite_eq_left hi, ite_eq_left hi, map_zsmul, map_zsmul, pairing_axis,
      zsmul_eq_mul, zsmul_eq_mul, mul_comm]
    rfl
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero, map_zero]

include hτ g in
theorem dual_ext {b c : geometricDual F K S.torus}
    (h : ∀ i, b (ofAdd (S.axis i)) = c (ofAdd (S.axis i))) : b = c := by
  apply MonoidHom.ext
  intro y
  rw [← ofAdd_toAdd y, ← S.expand_axis hτ g y.toAdd, ofAdd_sum, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ g.pos
  · rw [ite_eq_left hi, ofAdd_zsmul, map_zpow, map_zpow, h]
  · rw [ite_eq_right hi, ofAdd_zero, map_one, map_one]

/-- Dual torus point with prescribed values on the positive axes. -/
def dual (hτ : Function.Involutive τ) (g : Gauge τ K) (b : I → ℂˣ) : geometricDual F K S.torus where
  toFun y := ∏ i, if i ∈ g.pos then b i ^ S.exponent hτ i y.toAdd else 1
  map_one' := by simp
  map_mul' y z := by
    simp only [toAdd_mul, map_add, zpow_add, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp

theorem dual_axis (b : I → ℂˣ) (hb : ∀ i, b (i.comp τ.toAlgHom) = (b i)⁻¹) (j : I) :
    S.dual hτ g b (ofAdd (S.axis j)) = b j := by
  have he (i : I) (hi : i ∈ g.pos) : S.dual hτ g b (ofAdd (S.axis i)) = b i := by
    change (∏ k, if k ∈ g.pos then b k ^ S.exponent hτ k (S.axis i) else 1) = b i
    rw [Fintype.prod_eq_single i]
    · rw [ite_eq_left hi, S.exponent_axis hτ g i i hi hi, ite_eq_left rfl, zpow_one]
    · intro k hk
      by_cases h : k ∈ g.pos
      · rw [ite_eq_left h, S.exponent_axis hτ g k i h hi, ite_eq_right (Ne.symm hk), zpow_zero]
      · rw [ite_eq_right h]
  by_cases hj : j ∈ g.pos
  · exact he j hj
  have h := he (j.comp τ.toAlgHom) ((g.flip j).mpr hj)
  rw [axis_neg, ofAdd_neg, map_inv, hb] at h
  exact inv_injective h

end Langlands.Endoscopy.Weighted.RootOrbitUnits.OrbitTorus
