import Langlands.Representation.RealReductive.CompactCartanSliceData
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint

noncomputable section

open Filter Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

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

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "L" => ComplexGroupLieAlgebra I G
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

/-- Diagonal coefficients of the adjoint operator in a sorted Cartan weight
basis. For an element fixing the Cartan these are the eigenvalues. -/
def cartanSliceAdjointEigenvalue {X₀ : R.cartanSliceSubalgebra 𝔱}
    (B : SortedWeightBasis H X₀) (g : G) (i : Fin B.n) : ℂ :=
  B.b.coord i (complexGroupAdjoint I g (B.b i))

theorem complexGroupAdjoint_fixes_cartanSliceSubalgebra {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (Y : H) :
    complexGroupAdjoint I g (Y : L) = Y := by
  obtain ⟨Z, rfl⟩ := (eH).surjective Y
  change complexGroupAdjoint I g (e𝔤 (Z : R.complexLieAlgebra)) = e𝔤 Z
  rw [R.complexGroupAdjoint_apply_transport, R.complexAdjoint_fixes_complexCartan hfix]

theorem complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G} (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis H X₀) (i : Fin B.n) :
    complexGroupAdjoint I g (B.b i) = R.cartanSliceAdjointEigenvalue B g i • B.b i := by
  classical
  suffices ∃ c : ℂ, c • B.b i = complexGroupAdjoint I g (B.b i) by
    obtain ⟨c, hc⟩ := this
    rw [cartanSliceAdjointEigenvalue, ← hc]
    simp
  by_cases hi : B.w i = 0
  · have hb := (B.zero i (by simp [realWeight, hi])).1
    exact ⟨1, (one_smul ℂ _).trans
      (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix ⟨B.b i, hb⟩).symm⟩
  let J := (e𝔤).symm.trans ((R.complexAdjoint g).trans e𝔤)
  have hJ (Y : L) : J Y = complexGroupAdjoint I g Y := by
    obtain ⟨Z, rfl⟩ := (e𝔤).surjective Y
    change J (e𝔤 Z) = complexGroupAdjoint I g (e𝔤 Z)
    rw [R.complexGroupAdjoint_apply_transport]
    simp [J]
  have hw : J (B.b i) ∈ LieModule.weightSpace L (B.w i) := by
    rw [LieModule.mem_weightSpace]
    intro Y
    calc
      ⁅(Y : L), J (B.b i)⁆ = J ⁅(Y : L), B.b i⁆ := by
        rw [LieEquiv.map_lie, hJ Y, R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix Y]
      _ = B.w i Y • J (B.b i) := by rw [B.lie_eq, map_smul]
  let b : LieModule.weightSpace L (B.w i) := ⟨B.b i, B.mem i⟩
  have hb : b ≠ 0 := fun h => B.b.ne_zero i (congrArg Subtype.val h)
  have hd := (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱).finrank_weightSpace (B.w i) hi
    (B.weightSpace_ne_bot i)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp hd ⟨J (B.b i), hw⟩
  exact ⟨c, (congrArg Subtype.val hc).trans (hJ (B.b i))⟩

theorem realWeight_zero_of_cartanSliceAdjointEigenvalue_eq_one
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G} (hg : R.IsRegular g)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis H X₀)
    (i : Fin B.n) (hi : R.cartanSliceAdjointEigenvalue B g i = 1) :
    realWeight B.w X₀ i = 0 := by
  have he := R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix B i
  rw [hi, one_smul] at he
  obtain ⟨Y, hY⟩ := (e𝔤).surjective (B.b i)
  change e𝔤 Y = B.b i at hY
  have hy : R.complexAdjoint g Y = Y := by
    apply (e𝔤).injective
    change e𝔤 (R.complexAdjoint g Y) = e𝔤 Y
    rw [← R.complexGroupAdjoint_apply_transport, hY, he]
  have hYH := (R.complexAdjoint_fixed_iff_mem_complexCartan hg h𝔱 hfix Y).mp hy
  have hb : B.b i ∈ H := ⟨Y, hYH, hY⟩
  have hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  have hz := congrArg Subtype.val (hC.isLieAbelian.trivial X₀ ⟨B.b i, hb⟩)
  change ⁅(X₀ : L), B.b i⁆ = 0 at hz
  rw [B.lie_eq] at hz
  exact congrArg Complex.re ((smul_eq_zero.mp hz).resolve_right (B.b.ne_zero i))

/-- On a translated exponential slice through a regular Cartan element, the
central derivative multiplies each normalized exponential term by its Verma scalar. -/
theorem rightEnvelopingEvaluation_mul_cartanSliceDenominator
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {X₀ : R.cartanSliceSubalgebra 𝔱}
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) (g : G) (hg : R.IsRegular g)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    (f : ManifoldTestFunction I G) (hf : IsConjugationInvariantNear (f : G → ℂ) g)
    {J : Type*} [Fintype J] (ν : J → H →ₗ[ℂ] ℂ) (κ : J → ℂ)
    (hexp : ∀ᶠ y in 𝓝 (0 : 𝔱), (f : G → ℂ) (g * R.cartanSlice 𝔱 y) =
      ∑ j, geometricExponential ((ν j).comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => R.cartanSliceAdjointEigenvalue B g i) (κ j) y)
    (z : R.envelopingCenter) :
    rightEnvelopingEvaluation g f (R.expChartEnvelopingEquiv z.val) *
        (∏ i : B.NegativeLetterIndex, (1 - R.cartanSliceAdjointEigenvalue B g i)) =
      ∑ j, highestWeightVermaCentralCharacter
        (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) hX (ν j)
        (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z) * κ j := by
  let : T2Space G := R.t2Space
  let hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  let a := R.cartanSliceAdjointEigenvalue B g
  let Q := ∏ i : B.NegativeLetterIndex, (1 - a i)
  have ha := R.realWeight_zero_of_cartanSliceAdjointEigenvalue_eq_one h𝔱 hg hfix B
  have hQ : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun hi => (ne_of_lt i.2) (ha i hi.symm)
  have h := rightEnvelopingEvaluation_center_of_cartanExpansion B hC hX hC.isLieAbelian
    (R.cartanSlice 𝔱) (R.contMDiff_cartanSlice 𝔱) (R.cartanSlice_zero 𝔱)
    (R.cartanSlice_add 𝔱 h𝔱) (R.cartanSliceEquiv 𝔱).toLinearEquiv
    (R.baseChange_sliceTangent_cartanSlice 𝔱) g a ha
    (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix)
    (R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix B)
    f hf ν κ hexp (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  change rightEnvelopingEvaluation g f (R.expChartEnvelopingEquiv z.val) = _ at h
  change _ * Q = _
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hzero : geometricExponential ((ν j).comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
      (cartanSliceRootForm B (R.cartanSliceEquiv 𝔱).toLinearEquiv)
      (fun i => a i) (κ j) 0 = κ j * Q⁻¹ := by
    simp only [geometricExponential, TensorProduct.tmul_zero, map_zero, Complex.exp_zero,
      mul_one, Finset.prod_inv_distrib, Q]
  rw [hzero, ← mul_assoc, mul_assoc (_ * _), inv_mul_cancel₀ hQ, mul_one]

end Langlands.RealReductive.RealReductiveGroup
