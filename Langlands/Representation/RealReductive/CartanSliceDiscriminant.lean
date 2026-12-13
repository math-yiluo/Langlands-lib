import Langlands.Representation.RealReductive.RegularCartanNumerator
import Langlands.Representation.RealReductive.CartanWeylDiscriminant
import Langlands.Representation.RealReductive.CartanPositiveSystemExists

/-! # The Weyl discriminant in the root coordinates of a Cartan slice -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)

/-- The real-linear restriction of a weight in the sorted slice basis. -/
def cartanSliceWeight (i : Fin B.n) : 𝔱 →ₗ[ℝ] ℂ :=
  R.cartanSliceRestrictForm 𝔱 (weightForm (B.weightSpace_ne_bot i))

private theorem sliceForm_ext {f g : H →ₗ[ℂ] ℂ}
    (h : ∀ X : 𝔱, f (eH (R.complexCartanOne X)) = g (eH (R.complexCartanOne X))) :
    f = g := by
  have he : f.comp (eH).toLinearEquiv.toLinearMap = g.comp (eH).toLinearEquiv.toLinearMap :=
    R.complexCartan_ext h
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (eH).surjective x
  exact LinearMap.congr_fun he y

private theorem weight_eq_sliceForm (i : Fin B.n) :
    B.w i = R.cartanSliceForm 𝔱 (R.cartanSliceWeight B i) := by
  change ⇑(weightForm (B.weightSpace_ne_bot i)) = _
  congr 1
  apply R.sliceForm_ext
  intro X
  rw [R.cartanSliceForm_apply_transport, R.complexCartanForm_one]
  rfl

private theorem mem_rootSpace_sliceWeight (i : Fin B.n) :
    (e𝔤).symm (B.b i) ∈ R.cartanRootSpace 𝔱 (R.cartanSliceWeight B i) := by
  apply (R.mem_cartanRootSpace 𝔱).mpr
  intro Y
  refine (show Function.Injective ⇑(e𝔤) from (e𝔤).injective) ?_
  rw [LieEquiv.map_lie, map_smul, LieEquiv.apply_symm_apply]
  exact B.lie_eq i (eH (R.complexCartanOne Y))

theorem isCartanRoot_sliceWeight (i : B.NegativeLetterIndex) :
    R.IsCartanRoot 𝔱 (R.cartanSliceWeight B i) := by
  constructor
  · intro h
    have hz : R.cartanSliceForm 𝔱 (R.cartanSliceWeight B i) = 0 := by
      apply R.sliceForm_ext
      intro X
      rw [R.cartanSliceForm_apply_transport, R.complexCartanForm_one, h]
      rfl
    exact (ne_of_lt i.2) (by rw [realWeight, R.weight_eq_sliceForm B i, hz]; rfl)
  · apply (R.cartanRootSpace 𝔱 _).ne_bot_iff.mpr
    exact ⟨_, R.mem_rootSpace_sliceWeight B i, fun he => B.b.ne_zero i (by simpa using he)⟩

private theorem exists_sliceWeight {α : 𝔱 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔱 α) :
    ∃ i : Fin B.n, R.cartanSliceWeight B i = α := by
  obtain ⟨Y, hY, hn⟩ := (R.cartanRootSpace 𝔱 α).ne_bot_iff.mp hα.2
  have hm : e𝔤 Y ∈ LieModule.weightSpace (ComplexGroupLieAlgebra 𝓘(ℝ, R.lieAlgebra) G) ⇑(R.cartanSliceForm 𝔱 α) := by
    rw [LieModule.mem_weightSpace]
    intro Z
    obtain ⟨z, rfl⟩ := (eH).surjective Z
    change ⁅e𝔤 (z : R.complexLieAlgebra), e𝔤 Y⁆ = _
    rw [← LieEquiv.map_lie, lie_eq_complexCartanForm R hY, map_smul,
      ← R.cartanSliceForm_apply_transport 𝔱 α z]
    rfl
  have hre : B.b.repr (e𝔤 Y) ≠ 0 := by simpa using hn
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hre
  have hw := weight_eq_of_basis_repr_ne_zero B.b B.w B.mem hm (Finsupp.mem_support_iff.mp hi)
  refine ⟨i, LinearMap.ext fun X => ?_⟩
  have he := congrFun hw (eH (R.complexCartanOne X))
  rw [R.cartanSliceForm_apply_transport, R.complexCartanForm_one] at he
  exact he

private theorem sliceWeight_injective : Function.Injective
    (fun i : B.NegativeLetterIndex => R.cartanSliceWeight B i) := by
  intro i j he
  apply Subtype.ext
  apply B.line _ _ (fun h => (ne_of_lt i.2) ((B.realWeight_eq_zero_iff i).mpr h))
  change R.cartanSliceWeight B i = R.cartanSliceWeight B j at he
  rw [R.weight_eq_sliceForm B i, R.weight_eq_sliceForm B j, he]

private theorem sliceWeight_positiveSystem (h𝔱 : R.IsThetaStableCartan 𝔱) :
    R.IsCartanPositiveSystem 𝔱 (Finset.univ.image
      (fun i : B.NegativeLetterIndex => R.cartanSliceWeight B i)) := by
  let P := Finset.univ.image (fun i : B.NegativeLetterIndex => R.cartanSliceWeight B i)
  let l (α : 𝔱 →ₗ[ℝ] ℂ) := (R.cartanSliceForm 𝔱 α X₀).re
  have ladd (α β) : l (α + β) = l α + l β := by
    have he : R.cartanSliceForm 𝔱 (α + β) = R.cartanSliceForm 𝔱 α + R.cartanSliceForm 𝔱 β := by
      apply R.sliceForm_ext
      intro X
      simp only [LinearMap.add_apply, cartanSliceForm_apply_transport, complexCartanForm_one]
    simp only [l, he, LinearMap.add_apply, Complex.add_re]
  have lneg (α) : l (-α) = -l α := by
    have he : R.cartanSliceForm 𝔱 (-α) = -R.cartanSliceForm 𝔱 α := by
      apply R.sliceForm_ext
      intro X
      simp only [LinearMap.neg_apply, cartanSliceForm_apply_transport, complexCartanForm_one]
    simp only [l, he, LinearMap.neg_apply, Complex.neg_re]
  have hw (i : Fin B.n) : l (R.cartanSliceWeight B i) = realWeight B.w X₀ i := by
    rw [realWeight, R.weight_eq_sliceForm B i]
  have hm (α) : α ∈ P ↔ R.IsCartanRoot 𝔱 α ∧ l α < 0 := by
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨R.isCartanRoot_sliceWeight B i, (hw i).trans_lt i.2⟩
    · rintro ⟨ha, hl⟩
      obtain ⟨i, rfl⟩ := R.exists_sliceWeight B ha
      exact Finset.mem_image.mpr ⟨⟨i, (hw i).symm.trans_lt hl⟩, Finset.mem_univ _, rfl⟩
  change R.IsCartanPositiveSystem 𝔱 P
  refine ⟨fun α => ?_, fun α ha hn => ?_, fun α ha β hb hs => ?_⟩
  · rw [hm, hm, lneg]
    constructor
    · intro ha
      have hn : l α ≠ 0 := by
        obtain ⟨i, rfl⟩ := R.exists_sliceWeight B ha
        rw [hw]
        intro hz
        have he := (B.zero i hz).2
        apply ha.1
        exact LinearMap.ext fun X => congrFun he (eH (R.complexCartanOne X))
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨isCartanRoot_neg h𝔱 ha, neg_neg_of_pos h⟩
    · rintro (ha|ha)
      · exact ha.1
      · simpa only [neg_neg] using isCartanRoot_neg h𝔱 ha.1
  · have hh := (hm _).mp hn
    rw [lneg] at hh
    exact (neg_pos.mpr ((hm _).mp ha).2).not_ge hh.2.le
  · exact (hm _).mpr ⟨hs, (ladd α β).trans_lt (add_neg ((hm _).mp ha).2 ((hm _).mp hb).2)⟩

theorem cartanSliceAdjointEigenvalue_eq_rootCharacter (h𝔱 : R.IsThetaStableCartan 𝔱)
    (g : R.cartanSubgroup 𝔱) (i : B.NegativeLetterIndex) :
    R.cartanSliceAdjointEigenvalue B ((g : R.zeroGroup) : G) i =
      (R.cartanRootCharacter 𝔱 (R.cartanSliceWeight B i) g : ℂ) := by
  have he := congrArg (e𝔤) (complexAdjoint_eq_cartanRootCharacter_smul h𝔱
    (R.isCartanRoot_sliceWeight B i) g (R.mem_rootSpace_sliceWeight B i))
  rw [← R.complexGroupAdjoint_apply_transport, map_smul, LieEquiv.apply_symm_apply] at he
  apply smul_left_injective ℂ (B.b.ne_zero i)
  exact (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱.1
    (R.mem_cartanSubgroup.mp g.2) B i).symm.trans he

/-- The discriminant paired by opposite roots, indexed by negative slice letters. -/
theorem weylDiscriminant_eq_sliceProduct (h𝔱 : R.IsThetaStableCartan 𝔱)
    (g : R.cartanSubgroup 𝔱) :
    (R.weylDiscriminant ((g : R.zeroGroup) : G) : ℂ) =
      ∏ i : B.NegativeLetterIndex,
        (1 - R.cartanSliceAdjointEigenvalue B ((g : R.zeroGroup) : G) i) *
        (1 - (R.cartanSliceAdjointEigenvalue B ((g : R.zeroGroup) : G) i)⁻¹) := by
  rw [weylDiscriminant_eq_rootProduct h𝔱 (R.sliceWeight_positiveSystem B h𝔱) g,
    Finset.prod_image (R.sliceWeight_injective B).injOn]
  exact Finset.prod_congr rfl fun i _ => by rw [R.cartanSliceAdjointEigenvalue_eq_rootCharacter B h𝔱 g i]

/-- Nonvanishing of the negative factors detects regularity on the Cartan subgroup. -/
theorem isRegular_iff_sliceEigenvalue_ne (h𝔱 : R.IsThetaStableCartan 𝔱)
    (g : R.cartanSubgroup 𝔱) :
    R.IsRegular ((g : R.zeroGroup) : G) ↔ ∀ i : B.NegativeLetterIndex,
      R.cartanSliceAdjointEigenvalue B ((g : R.zeroGroup) : G) i ≠ 1 := by
  rw [IsRegular, ← Complex.ofReal_ne_zero, R.weylDiscriminant_eq_sliceProduct B h𝔱 g]
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, mul_ne_zero_iff, sub_ne_zero]
  exact forall_congr' fun i => by simp [ne_comm]

/-- The factor converting the slice product to the square root of the discriminant
is the square root of the product of the absolute eigenvalues. -/
theorem norm_sliceProduct (h𝔱 : R.IsThetaStableCartan 𝔱) (g : R.cartanSubgroup 𝔱) :
    ‖∏ i : B.NegativeLetterIndex, (1 - R.cartanSliceAdjointEigenvalue B
      ((g : R.zeroGroup) : G) i)‖ =
      Real.sqrt |R.weylDiscriminant ((g : R.zeroGroup) : G)| *
        Real.sqrt (∏ i : B.NegativeLetterIndex,
          ‖R.cartanSliceAdjointEigenvalue B ((g : R.zeroGroup) : G) i‖) := by
  rw [← Real.sqrt_mul (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg _)]
  apply congrArg Real.sqrt
  rw [← Real.norm_eq_abs, ← Complex.norm_real, R.weylDiscriminant_eq_sliceProduct B h𝔱 g,
    norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [R.cartanSliceAdjointEigenvalue_eq_rootCharacter B h𝔱 g i]
  let z : ℂˣ := R.cartanRootCharacter 𝔱 (R.cartanSliceWeight B i) g
  have he : ‖1 - (z : ℂ)⁻¹‖ * ‖(z : ℂ)‖ = ‖1 - (z : ℂ)‖ := by
    rw [← norm_mul, sub_mul, one_mul, inv_mul_cancel₀ z.ne_zero, norm_sub_rev]
  rw [norm_mul, mul_assoc, he, sq]

end Langlands.RealReductive.RealReductiveGroup

