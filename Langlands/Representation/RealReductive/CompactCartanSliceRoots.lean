import Langlands.Representation.RealReductive.CartanRegularExponentialProof
import Langlands.Representation.RealReductive.CompactCartanRootCharacterDifferential
import Langlands.Representation.RealReductive.CompactCartanSliceData

/-! # The root factors on a compact Cartan slice -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
open scoped BigOperators ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤

/-- At a regular point fixing a Cartan, the fixed Lie algebra equals that Cartan. -/
theorem eq_fixedSubalgebra_of_isRegular_of_le {g : G} (hg : R.IsRegular g)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) (hle : 𝔱 ≤ R.fixedSubalgebra g) :
    𝔱 = R.fixedSubalgebra g := by
  have hc : (R.adjointDifference g).charpoly.coeff (LieAlgebra.rank ℝ R.lieAlgebra) ≠ 0 := by
    change R.weylDiscriminant g ≠ 0 at hg
    rw [(cartanRegularExponential R).1 g, R.weylDiscriminantCoefficients_eq_coeff_charpoly_adjointDifference]
      at hg
    exact hg
  apply LieSubalgebra.toSubmodule_injective
  apply Submodule.eq_of_le_of_finrank_le (show 𝔱.toSubmodule ≤ (R.fixedSubalgebra g).toSubmodule from hle)
  change Module.finrank ℝ (R.fixedSubalgebra g) ≤ Module.finrank ℝ 𝔱
  rw [R.finrank_cartan_eq_rank h𝔱]
  calc
    Module.finrank ℝ (R.fixedSubalgebra g) = Module.finrank ℝ (R.adjointDifference g).ker := by
      rw [R.ker_adjointDifference]
      rfl
    _ ≤ Module.finrank ℝ (Module.End.maxGenEigenspace (R.adjointDifference g) 0) := by
      rw [← Module.End.eigenspace_zero]
      exact Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace
    _ = (R.adjointDifference g).charpoly.natTrailingDegree :=
      LinearMap.finrank_maxGenEigenspace_zero_eq _
    _ ≤ LieAlgebra.rank ℝ R.lieAlgebra := Polynomial.natTrailingDegree_le_of_ne_zero hc

/-- Elements of the compact Cartan subgroup fix its complexified Cartan. -/
theorem complexAdjoint_fix_complexCartan (b : R.compactCartanSubgroup 𝔱)
    (x : R.complexCartanSubalgebra 𝔱) : R.complexAdjoint (b : G) (x : R.complexLieAlgebra) = x := by
  let e := (complexifiedLieSubalgebraEquiv 𝔱).toLinearEquiv
  have he : (R.complexAdjoint (b : G)).toLinearEquiv.toLinearMap.comp
      ((R.complexCartanSubalgebra 𝔱).toSubmodule.subtype.comp e.toLinearMap) =
      (R.complexCartanSubalgebra 𝔱).toSubmodule.subtype.comp e.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    change R.complexAdjoint (b : G) (c ⊗ₜ[ℝ] (y : R.lieAlgebra)) = c ⊗ₜ[ℝ] (y : R.lieAlgebra)
    rw [R.complexAdjoint_tmul, (R.mem_compactCartanSubgroup.mp b.property).2 _ y.property]
  obtain ⟨y, rfl⟩ := e.surjective x
  exact LinearMap.congr_fun he y

/-- The tangent adjoint action of a compact Cartan element fixes the Cartan in the chart. -/
theorem complexGroupAdjoint_fix_cartanSliceSubalgebra (b : R.compactCartanSubgroup 𝔱)
    (x : R.cartanSliceSubalgebra 𝔱) :
    complexGroupAdjoint I (b : G) (x : ComplexGroupLieAlgebra I G) = x := by
  obtain ⟨y, rfl⟩ := (eH).surjective x
  change complexGroupAdjoint I (b : G) (e𝔤 (y : R.complexLieAlgebra)) = e𝔤 (y : R.complexLieAlgebra)
  rw [R.complexGroupAdjoint_apply_transport, complexAdjoint_fix_complexCartan]

/-- No nonzero root vector is fixed at a regular element of the compact Cartan subgroup. -/
theorem complexAdjoint_ne_self_of_regular_compactCartan (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (b : R.compactCartanSubgroup 𝔱) (hb : R.IsRegular (b : G)) {α : 𝔱 →ₗ[ℝ] ℂ}
    (hα : α ≠ 0) {x : R.complexLieAlgebra} (hx : x ∈ R.cartanRootSpace 𝔱 α) (hx₀ : x ≠ 0) :
    R.complexAdjoint (b : G) x ≠ x := by
  intro hfix
  have hcartan := eq_fixedSubalgebra_of_isRegular_of_le hb h𝔱
    (fun Y hY => (R.mem_compactCartanSubgroup.mp b.property).2 Y hY)
  obtain ⟨u, v, huv⟩ := R.exists_eq_one_tmul_add_I_tmul x
  rw [huv] at hfix
  have hu : u ∈ 𝔱 := hcartan.symm ▸ (R.mem_fixedSubalgebra.mpr (by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hfix))
  have hv : v ∈ 𝔱 := hcartan.symm ▸ (R.mem_fixedSubalgebra.mpr (by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hfix))
  have hxH : x ∈ R.complexCartanSubalgebra 𝔱 := by
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨u, hu⟩ : 𝔱) + Complex.I ⊗ₜ[ℝ] (⟨v, hv⟩ : 𝔱), ?_⟩
    rw [map_add]
    exact huv.symm
  apply hα
  ext y
  have hz := congrArg Subtype.val
    ((R.isLieAbelian_complexCartan h𝔱).trivial (R.complexCartanOne y) ⟨x, hxH⟩)
  change ⁅(R.complexCartanOne y : R.complexLieAlgebra), x⁆ = 0 at hz
  rw [R.coe_complexCartanOne, (R.mem_cartanRootSpace 𝔱).mp hx y] at hz
  exact (smul_eq_zero.mp hz).resolve_right hx₀

namespace CompactCartanSliceBasis

variable {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)

/-- The root opposite each negative letter is a positive root, with every positive root appearing once. -/
def negativeLetterEquiv (h𝔱 : R.IsCompactCartan 𝔱) :
    B.basis.NegativeLetterIndex ≃ R.positiveRootsOf 𝔱 X₀ := by
  let f (i : B.basis.NegativeLetterIndex) : R.positiveRootsOf 𝔱 X₀ := by
    have hi : ((B.label i) X₀).im < 0 := (B.realWeight_eq i).symm ▸ i.2
    have hne : B.label i ≠ 0 := fun h => by simp [h] at hi
    refine ⟨-B.label i, (compactCartanRootNegation R 𝔱 h𝔱 _ (B.isRoot_label i hne)).2, ?_⟩
    simpa only [LinearMap.neg_apply, Complex.neg_im] using neg_pos.mpr hi
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have heq : B.label i = B.label j := neg_injective (congrArg Subtype.val hij)
    apply Subtype.ext
    refine B.basis.line _ _ (fun h => (ne_of_lt i.2) ((B.basis.realWeight_eq_zero_iff i).mpr h)) ?_
    rw [B.weight_eq i, B.weight_eq j, heq]
  · rintro ⟨α, hα, hpos⟩
    obtain ⟨i, hi⟩ := B.exists_label (-α) (compactCartanRootNegation R 𝔱 h𝔱 _ hα).2
    have hneg : realWeight B.basis.w (R.cartanSliceChamber 𝔱 X₀) i < 0 := by
      rw [B.realWeight_eq, hi, LinearMap.neg_apply, Complex.neg_im]
      exact neg_neg_of_pos hpos
    refine ⟨⟨i, hneg⟩, Subtype.ext ?_⟩
    change -B.label i = α
    rw [hi, neg_neg]

@[simp]
theorem negativeLetterEquiv_apply (h𝔱 : R.IsCompactCartan 𝔱) (i : B.basis.NegativeLetterIndex) :
    (B.negativeLetterEquiv h𝔱 i : 𝔱 →ₗ[ℝ] ℂ) = -B.label i := rfl

/-- A basis vector of zero weight has adjoint eigenvalue one. Other eigenvalues are root characters. -/
def adjointEigenvalue (h𝔱 : R.IsCompactCartan 𝔱) (b : R.compactCartanSubgroup 𝔱)
    (i : Fin B.basis.n) : ℂ := by
  classical
  exact if B.label i = 0 then 1 else
    (R.cartanRootCharacter 𝔱 (B.label i) (R.compactCartanToCartan h𝔱 b) : ℂ)

private theorem complexAdjoint_apply_eigenvector (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.compactCartanSubgroup 𝔱) (i : Fin B.basis.n) :
    R.complexAdjoint (b : G) ((e𝔤).symm (B.basis.b i)) =
      B.adjointEigenvalue h𝔱 b i • (e𝔤).symm (B.basis.b i) := by
  by_cases hi : B.label i = 0
  · have hz : realWeight B.basis.w (R.cartanSliceChamber 𝔱 X₀) i = 0 := by
      simp [B.realWeight_eq, hi]
    obtain ⟨y, hy, he⟩ := (B.basis.zero i hz).1
    have hy' : (e𝔤).symm (B.basis.b i) = y := by rw [← he]; exact (e𝔤).symm_apply_apply y
    rw [hy', adjointEigenvalue, ite_eq_left hi, one_smul]
    exact complexAdjoint_fix_complexCartan b ⟨y, hy⟩
  · rw [adjointEigenvalue, ite_eq_right hi]
    exact R.complexAdjoint_eq_cartanRootCharacter_smul h𝔱.isThetaStableCartan
      (B.isRoot_label i hi) (R.compactCartanToCartan h𝔱 b) (B.mem_rootSpace i)

/-- The diagonal adjoint action in the chart has the same eigenvalues. -/
theorem complexGroupAdjoint_apply_eigenvector (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.compactCartanSubgroup 𝔱) (i : Fin B.basis.n) :
    complexGroupAdjoint I (b : G) (B.basis.b i) = B.adjointEigenvalue h𝔱 b i • B.basis.b i := by
  have h := B.complexAdjoint_apply_eigenvector h𝔱 b i
  have he := congrArg (e𝔤) h
  rw [← R.complexGroupAdjoint_apply_transport, map_smul, LieEquiv.apply_symm_apply] at he
  exact he

/-- At regular points only Cartan basis vectors can have adjoint eigenvalue one. -/
theorem realWeight_zero_of_adjointEigenvalue_one (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.compactCartanSubgroup 𝔱) (hb : R.IsRegular (b : G)) (i : Fin B.basis.n)
    (hi : B.adjointEigenvalue h𝔱 b i = 1) : realWeight B.basis.w (R.cartanSliceChamber 𝔱 X₀) i = 0 := by
  have hfix := B.complexAdjoint_apply_eigenvector h𝔱 b i
  rw [hi, one_smul] at hfix
  by_contra hn
  have hl : B.label i ≠ 0 := fun h => hn (by simp [B.realWeight_eq, h])
  exact complexAdjoint_ne_self_of_regular_compactCartan h𝔱.1 b hb hl (B.mem_rootSpace i)
    (by simpa using B.basis.b.ne_zero i) hfix

/-- In a translated Cartan slice the adjoint eigenvalue acquires the exponential of its label. -/
theorem adjointEigenvalue_mul_slice (h𝔱 : R.IsCompactCartan 𝔱)
    (b : R.compactCartanSubgroup 𝔱) (y : 𝔱) (i : Fin B.basis.n) :
    B.adjointEigenvalue h𝔱 (b * ⟨R.cartanSlice 𝔱 y, R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱.1 y⟩) i =
      B.adjointEigenvalue h𝔱 b i * Complex.exp (B.label i y) := by
  by_cases hi : B.label i = 0
  · simp [adjointEigenvalue, hi]
  · let z : R.compactCartanSubgroup 𝔱 :=
      ⟨R.cartanSlice 𝔱 y, R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱.1 y⟩
    change B.adjointEigenvalue h𝔱 (b * z) i = _
    simp only [adjointEigenvalue, ite_eq_right hi, map_mul, Units.val_mul]
    congr 1
    exact R.cartanRootCharacter_eq_exp_of_coe_eq_exp h𝔱.isThetaStableCartan
      (B.isRoot_label i hi) y (R.compactCartanToCartan h𝔱 z) rfl

/-- The slice weight form of a negative letter is the complexification of its real label. -/
theorem cartanSliceRootForm_eq (i : B.basis.NegativeLetterIndex) :
    cartanSliceRootForm B.basis (R.cartanSliceEquiv 𝔱).toLinearEquiv i = (B.label i).liftBaseChange ℂ := by
  apply LinearMap.ext
  intro x
  rw [cartanSliceRootForm_apply, B.weight_eq]
  exact R.cartanSliceForm_apply_equiv 𝔱 (B.label i) x

/-- The geometric denominator equals the product of the opposite-root factors in the character formula. -/
theorem prod_negativeFactors_eq (h𝔱 : R.IsCompactCartan 𝔱) (b : R.compactCartanSubgroup 𝔱)
    (ζ : (𝔱 →ₗ[ℝ] ℂ) → ℂ)
    (hζ : ∀ α ∈ R.positiveRootsOf 𝔱 X₀, ∀ x ∈ R.rootSpace 𝔱 (-α),
      R.complexAdjoint (b : G) x = ζ α • x) :
    (∏ i : B.basis.NegativeLetterIndex, (1 - B.adjointEigenvalue h𝔱 b i)) =
      ∏ᶠ α ∈ R.positiveRootsOf 𝔱 X₀, (1 - ζ α) := by
  classical
  let e := B.negativeLetterEquiv h𝔱
  let : Fintype (R.positiveRootsOf 𝔱 X₀) := Fintype.ofEquiv _ e
  rw [← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype]
  refine Fintype.prod_equiv e _ _ fun i => congrArg (1 - ·) ?_
  let x := (e𝔤).symm (B.basis.b i)
  have hx : x ∈ R.rootSpace 𝔱 (-(e i : 𝔱 →ₗ[ℝ] ℂ)) := by
    change x ∈ R.rootSpace 𝔱 (-((B.negativeLetterEquiv h𝔱 i : R.positiveRootsOf 𝔱 X₀) : 𝔱 →ₗ[ℝ] ℂ))
    rw [B.negativeLetterEquiv_apply, neg_neg]
    exact B.mem_rootSpace i
  exact (smul_left_injective ℂ (m := x) (by simpa [x] using B.basis.b.ne_zero i))
    ((B.complexAdjoint_apply_eigenvector h𝔱 b i).symm.trans (hζ (e i) (e i).2 x hx))

end CompactCartanSliceBasis

end Langlands.RealReductive.RealReductiveGroup
