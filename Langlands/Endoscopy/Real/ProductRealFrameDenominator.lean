import Langlands.Endoscopy.Real.ProductRealSpectrum
import Langlands.Endoscopy.Real.ProductRealQuotient

/-! # Comparing the coordinate denominator with the Weyl denominator -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open RealReductive RealReductive.RealReductiveGroup CM

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {s : Shape} (F : Frame R 𝔥 P s)

local notation "B" => R.rhoCover 𝔥 P
local notation "H" => R.cartanSubgroup 𝔥
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht

/-- Evaluate the frame coordinates at a point of the Cartan. -/
def values (b : H) : Coordinates s := fun j => F.coord j b

/-- The cover coordinate divided by the half-sum monomial. -/
def coverFactor (y : B) : ℂˣ :=
  y.val.2 / ∏ j, F.values y.val.1 j ^ (j.val + s.NO % 2)

theorem weightLift_values (e : Index s → ℤ) (y : B) :
    (F.weightLift e y : ℂ) = (F.coverFactor y : ℂ) *
      ∏ j, ((F.values y.val.1 j ^ e j : ℂˣ) : ℂ) := by
  rw [weightLift, rhoCoverCharacter_apply, MonoidHom.div_apply]
  simp only [MonoidHom.finsetProd_apply, MonoidHom.zpow_apply, MonoidHom.pow_apply,
    coverFactor, values, Units.val_mul, Units.val_div_eq_div_val, Units.coe_prod]
  ring

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)]

private def rootMonomial (t : Coordinates s) (j : Index s) : RootAt j → ℂˣ
  | .inl _ => t j ^ 2
  | .inr (i,true) => t j * t (i.castLE j.isLt.le)
  | .inr (i,false) => t j / t (i.castLE j.isLt.le)

include hc ht hP in
private theorem rootCharacter_values (b : H) (j : Index s) (r : RootAt j) :
    R.cartanRootCharacter 𝔥 (F.index ⟨j,r⟩).val b = rootMonomial (F.values b) j r := by
  have hb : b ∈ connectedComponent (1 : H) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  obtain ⟨Y,hY⟩ := R.exists_cartanZeroExp_of_mem_connectedComponent hc ht.1 hb
  apply Units.ext
  rw [cartanRootCharacter_cartanZeroExp_of_finrank_one
    (R.finrank_cartanRootSpace_eq_one hh (hP.isCartanRoot (F.index ⟨j,r⟩).property)) Y b hY.symm,
    F.value]
  rcases r with _|⟨i,_|_⟩ <;>
    simp [rootValue, rootMonomial, values, Units.val_div_eq_div_val,
      F.exponential _ Y b hY.symm, Complex.exp_add, Complex.exp_sub, two_mul, pow_two]

private theorem prod_rootMonomial (t : Coordinates s) (j : Index s) :
    (∏ r : RootAt j, (1 - ((rootMonomial t j r)⁻¹ : ℂˣ).val)) =
      (1 - ((t j)⁻¹ : ℂˣ).val ^ 2) ^ (s.NO % 2) *
        ∏ i ∈ Finset.Iio j, (1 - ((t j)⁻¹ * t i : ℂˣ).val) * (1 - ((t j * t i)⁻¹ : ℂˣ).val) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  congr 1
  · simp only [rootMonomial, ← inv_pow, Units.val_pow_eq_pow_val, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · refine Finset.prod_bij (fun i _ => i.castLE j.isLt.le) ?_ ?_ ?_ ?_
    · exact fun i _ => Finset.mem_Iio.mpr i.isLt
    · exact fun _ _ _ _ he => Fin.ext (congrArg (@Fin.val (s.NO / 2)) he)
    · intro i hi
      exact ⟨⟨i.val,show i < j from Finset.mem_Iio.mp hi⟩,Finset.mem_univ _,rfl⟩
    · intro i _
      rw [Fintype.prod_bool,rootMonomial,rootMonomial,mul_comm]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]

include hc ht hP in
theorem roots_values (b : H) :
    (∏ α ∈ P, (1 - ((R.cartanRootCharacter 𝔥 α b)⁻¹ : ℂˣ).val)) = roots (F.values b) := by
  rw [← Finset.prod_coe_sort, roots]
  simp_rw [← prod_rootMonomial]
  rw [← Fintype.prod_sigma']
  symm
  apply Fintype.prod_equiv F.index
  rintro ⟨j,r⟩
  rw [F.rootCharacter_values hc ht hP]

include hc ht hP in
theorem weylDenominator_values (y : B) :
    R.weylDenominator 𝔥 P y = (F.coverFactor y : ℂ) * denominator (F.values y.val.1) := by
  rw [weylDenominator, F.roots_values hc ht hP, denominator_eq, coverFactor,
    Units.val_div_eq_div_val, Units.coe_prod]
  simp only [Units.val_pow_eq_pow_val]
  have hn : (∏ j, (F.values y.val.1 j : ℂ) ^ (j.val + s.NO % 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Units.ne_zero _)
  rw [← mul_assoc, div_mul_cancel₀ _ hn]

include hc ht hP in
theorem denominator_values_ne (b : H) (hb : R.IsRegular (b.val : G)) :
    denominator (F.values b) ≠ 0 := by
  obtain ⟨y,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 P b
  have hn := weylDenominator_ne_zero_of_isRegular hc hh hP y hb
  rw [F.weylDenominator_values hc ht hP] at hn
  exact (mul_ne_zero_iff.mp hn).2

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
