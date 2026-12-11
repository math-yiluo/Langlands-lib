import Langlands.Representation.RealReductive.CompactCartanCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanSliceData

/-! # Central characters in compact Cartan slice coordinates -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤ₘ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "e" => LieEnvelopingEquiv.complex R.expChartLieEquiv

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {X₀ : 𝔱} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "X" => R.cartanSliceChamber 𝔱 X₀
local notation "p" => R.compactPartInclusion 𝔱

/-- Evaluate the chart Verma central character on an ambient central element
using the highest weight obtained by subtracting the positive-root half sum. -/
def cartanSliceVermaCentralCharacter
    (h𝔱 : R.IsCompactCartan 𝔱) (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ) (z : R.envelopingCenter) : ℂ :=
  highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1)
    B.isRealRegular (R.cartanSliceForm 𝔱 (ν - rho Δ))
    (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)

set_option maxHeartbeats 600000 in
/-- In the exponential chart the Verma scalar at a parameter shifted by the
half sum of positive roots is the compact Cartan central character. -/
theorem highestWeightVermaCentralCharacter_cartanSlice
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀) (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (ν : 𝔱 →ₗ[ℝ] ℂ) (z : R.envelopingCenter) :
    R.cartanSliceVermaCentralCharacter h𝔱 B Δ ν z =
        R.compactCartanCentralCharacter h𝔱 hΔ ν z := by
  obtain ⟨-, -, V, _, _, π, w, hw, hkill, hweight, -, hcentral⟩ :=
    R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ ν
  let πₘ : 𝔤ₘ →ₗ⁅ℂ⁆ Module.End ℂ V := π.comp (e).symm.toLieHom
  let act := (LinearMap.applyₗ (R := ℂ) w).comp πₘ.toLinearMap
  let μ := R.cartanSliceForm 𝔱 (ν - rho Δ)
  let q : 𝔱 →ₗ[ℝ] (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) :=
    (LieSubalgebra.inclusion (le_inf le_rfl h𝔱.2)).toLinearMap
  have hpos : ∀ y ∈ positiveRootSubmodule H X, πₘ y w = 0 := by
    rw [positiveRootSubmodule_eq_span B.basis.b B.basis.w B.basis.mem]
    have hspan : Submodule.span ℂ
        (B.basis.b '' {i | 0 < realWeight B.basis.w X i}) ≤ act.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change 0 < realWeight B.basis.w X i at hi
      rw [B.realWeight_eq] at hi
      have hroot : B.label i ∈ Δ := by
        rw [hΔX₀]
        refine ⟨B.isRoot_label i (fun hz => ?_), hi⟩
        simp [hz] at hi
      apply LinearMap.mem_ker.mpr
      apply hkill ((B.label i).comp p) ⟨B.label i, hroot, rfl⟩
      exact (R.mem_rootSpace _).mpr fun Y =>
        (R.mem_cartanRootSpace 𝔱).mp (B.mem_rootSpace i) (p Y)
    exact fun y hy => LinearMap.mem_ker.mp (hspan hy)
  have hone (Y : 𝔱) :
      πₘ (R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] Y) : 𝔤ₘ) w =
        (ν - rho Δ) Y • w := by
    change π ((e).symm (e ((1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)))) w = _
    rw [LieEquiv.symm_apply_apply]
    have h := hweight (q Y)
    rw [rho_image_comp_of_surjective p (fun y => ⟨q y, rfl⟩) Δ] at h
    exact h
  have hμ : ∀ Y : H, πₘ (Y : 𝔤ₘ) w = μ Y • w := by
    let k := (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap
    have hk : (act.comp (H).incl.toLinearMap).comp k =
        ((LinearMap.toSpanSingleton ℂ V w).comp μ).comp k := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro c Y
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
      apply congrArg (c • ·)
      change πₘ (R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] Y) : 𝔤ₘ) w =
        μ (R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] Y)) • w
      simpa only [μ, R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]
        using hone Y
    intro Y
    obtain ⟨y, rfl⟩ := (R.cartanSliceEquiv 𝔱).surjective Y
    exact LinearMap.congr_fun hk y
  have hlift : (UniversalEnvelopingAlgebra.lift ℂ πₘ).comp
      R.expChartEnvelopingEquiv.toAlgHom = UniversalEnvelopingAlgebra.lift ℂ π := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro y
    change UniversalEnvelopingAlgebra.lift ℂ πₘ
      (LieEnvelopingEquiv.enveloping e (UniversalEnvelopingAlgebra.ι ℂ y)) =
        UniversalEnvelopingAlgebra.lift ℂ π (UniversalEnvelopingAlgebra.ι ℂ y)
    rw [LieEnvelopingEquiv.enveloping_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    change π ((e).symm (e y)) = π y
    rw [LieEquiv.symm_apply_apply]
  have hc := highestWeightVector_center (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1)
    B.isRealRegular μ πₘ w hpos hμ (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  change UniversalEnvelopingAlgebra.lift ℂ πₘ (R.expChartEnvelopingEquiv (z : U)) w = _ at hc
  rw [show UniversalEnvelopingAlgebra.lift ℂ πₘ (R.expChartEnvelopingEquiv (z : U)) =
    UniversalEnvelopingAlgebra.lift ℂ π (z : U) from DFunLike.congr_fun hlift (z : U),
    hcentral z] at hc
  exact smul_left_injective ℂ hw hc.symm

end Langlands.RealReductive.RealReductiveGroup
