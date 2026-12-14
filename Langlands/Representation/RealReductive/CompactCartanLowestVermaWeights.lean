import Langlands.Representation.RealReductive.VermaPartitionWeights
import Langlands.Representation.RealReductive.BlattnerModel
import Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
import Langlands.Representation.RealReductive.CompactCartanLowestVerma
import Langlands.Representation.RealReductive.CompactCartanRootOperators

/-! # Weight multiplicities of a lowest-weight Verma module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.RealReductive.Zuckerman Module
open scoped TensorProduct

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

theorem complexCartanLinearExtension_injective :
    Function.Injective (R.complexCartanLinearExtension (𝔱 := 𝔱)) := by
  intro a b h
  apply LinearMap.ext
  intro X
  rw [← R.complexCartanForm_one a, ← R.complexCartanForm_one b]
  exact LinearMap.congr_fun h _

private theorem opposite_sorted_basis_bijOn (X₀ : 𝔱)
    (B : SortedWeightBasis H (-Complex.I • R.complexCartanOne (-X₀)))
    (α : Fin B.n → W) (hw : ∀ i, B.w i = R.complexCartanForm (α i))
    (hb : ∀ i, B.b i ∈ R.cartanRootSpace 𝔱 (α i))
    (hc : ∀ β, R.IsRoot 𝔱 β → ∃ i, α i = β) :
    Set.BijOn α {i | realWeight B.w (-Complex.I • R.complexCartanOne (-X₀)) i < 0}
      (R.positiveRootsOf 𝔱 X₀) := by
  have he (i : Fin B.n) : realWeight B.w (-Complex.I • R.complexCartanOne (-X₀)) i =
      -(α i X₀).im := by
    simp [realWeight, hw, map_smul, R.complexCartanForm_one, Complex.mul_re]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hp : 0 < (α i X₀).im := neg_lt_zero.mp ((he i) ▸ (show realWeight B.w _ i < 0 from hi))
    refine ⟨⟨?_, (Submodule.ne_bot_iff _).mpr ⟨B.b i, hb i, B.b.ne_zero i⟩⟩, hp⟩
    intro h
    simp [h] at hp
  · intro i hi j _ hij
    refine B.line i j ?_ (by rw [hw, hw, hij])
    intro h
    change realWeight B.w _ i < 0 at hi
    simp [realWeight, h] at hi
  · intro β hβ
    obtain ⟨i, rfl⟩ := hc β hβ.1
    exact ⟨i, by rw [Set.mem_ofPred, he]; exact neg_lt_zero.mpr hβ.2, rfl⟩

set_option maxHeartbeats 600000 in
/-- The weights of the lowest-weight Verma module are counted by partitions in
all positive roots, translated by `lam + rho Δ`. -/
theorem compactCartanLowestVerma_weight_formula (h𝔱 : R.IsCompactCartan 𝔱)
    {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔ : Δ = R.positiveRootsOf 𝔱 X₀)
    (lam χ : W) :
    let d := R.compactCartanLowestVermaAction Δ X₀ lam
    FiniteDimensional ℂ (R.compactCartanWeightSpace d χ) ∧
      finrank ℂ (R.compactCartanWeightSpace d χ) = blattnerPartitions Δ (χ - (lam + rho Δ)) := by
  let X := -Complex.I • R.complexCartanOne (-X₀)
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα
  obtain ⟨B, α, hw, hb, hc⟩ := R.exists_sortedWeightBasis h𝔱 (-X₀) hneg
  let S := {i | realWeight B.w X i < 0}
  have hr : Set.BijOn α S Δ := hΔ.symm ▸ R.opposite_sorted_basis_bijOn X₀ B α hw hb hc
  dsimp only
  rw [R.compactCartanWeightSpace_eq_lieHomWeightSpace]
  exact verma_partition_formula B (R.isLieAbelian_complexCartan h𝔱.1)
    R.complexCartanLinearExtension α hw R.complexCartanLinearExtension_injective hr (lam + rho Δ) χ

variable (h𝔱 : R.IsCompactCartan 𝔱)

/-- Convert complex-valued real Cartan weights to complex-linear weights of the
Cartan subalgebra inside the compact Lie algebra. -/
def compactWeightEquiv : (𝔱 →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (R.complexCartanInK h𝔱 →ₗ[ℂ] ℂ) := by
  have hsurj : Function.Surjective (R.complexCartanLinearExtension (𝔱 := 𝔱)) := by
    intro f
    let a : 𝔱 →ₗ[ℝ] H := {
      toFun := R.complexCartanOne
      map_add' X Y := by
        apply Subtype.ext
        change (1 : ℂ) ⊗ₜ[ℝ] ((X : R.lieAlgebra) + Y) =
          (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) + (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
        rw [TensorProduct.tmul_add]
      map_smul' c X := by
        apply Subtype.ext
        change (1 : ℂ) ⊗ₜ[ℝ] (c • (X : R.lieAlgebra)) = c • ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))
        rw [TensorProduct.tmul_smul] }
    refine ⟨(f.restrictScalars ℝ).comp a, R.complexCartan_ext (fun X => ?_)⟩
    exact R.complexCartanForm_one _ X
  exact (LinearEquiv.ofBijective R.complexCartanLinearExtension
    ⟨R.complexCartanLinearExtension_injective, hsurj⟩).trans
      ((R.complexCartanInKEquiv h𝔱).toLinearEquiv.arrowCongr (LinearEquiv.refl ℂ ℂ))

@[simp] theorem compactWeightEquiv_apply (χ : W) (Y : H) :
    R.compactWeightEquiv h𝔱 χ (R.complexCartanInKEquiv h𝔱 Y) = R.complexCartanForm χ Y := by
  change R.complexCartanForm χ
    ((R.complexCartanInKEquiv h𝔱).symm (R.complexCartanInKEquiv h𝔱 Y)) = _
  rw [LieEquiv.symm_apply_apply]

theorem compactWeightEquiv_weightSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : W) :
    lieHomWeightSpace d (R.compactWeightEquiv h𝔱 χ) = R.compactCartanKWeightSpace h𝔱 d χ := by
  ext x
  rw [mem_lieHomWeightSpace, R.mem_compactCartanKWeightSpace_iff_complex]
  constructor
  · intro h Y
    simpa only [R.compactWeightEquiv_apply] using h (R.complexCartanInKEquiv h𝔱 Y)
  · intro h X
    obtain ⟨Y, rfl⟩ := (R.complexCartanInKEquiv h𝔱).surjective X
    exact (h Y).trans (congrArg (fun c : ℂ => c • x) (R.compactWeightEquiv_apply h𝔱 χ Y).symm)

theorem compactCartanLowestVerma_restricted_weight_formula
    {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔ : Δ = R.positiveRootsOf 𝔱 X₀)
    (lam χ : W) :
    let d := (R.compactCartanLowestVermaAction Δ X₀ lam).comp R.kAlgebra.incl
    FiniteDimensional ℂ (lieHomWeightSpace d (R.compactWeightEquiv h𝔱 χ)) ∧
      finrank ℂ (lieHomWeightSpace d (R.compactWeightEquiv h𝔱 χ)) =
        blattnerPartitions Δ (χ - (lam + rho Δ)) := by
  dsimp only
  rw [R.compactWeightEquiv_weightSpace]
  have he : R.compactCartanKWeightSpace h𝔱
      ((R.compactCartanLowestVermaAction Δ X₀ lam).comp R.kAlgebra.incl) χ =
      R.compactCartanWeightSpace (R.compactCartanLowestVermaAction Δ X₀ lam) χ := by
    ext x
    rw [R.mem_compactCartanKWeightSpace, R.mem_compactCartanWeightSpace]
    rfl
  rw [he]
  exact R.compactCartanLowestVerma_weight_formula h𝔱 hX₀ hΔ lam χ

end Langlands.RealReductive.RealReductiveGroup
