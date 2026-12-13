import Langlands.Representation.RealReductive.CompactCorootTransport
import Langlands.Representation.RealReductive.CartanOrbitWall
import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.RealCartanInverseCayleySplit
import Langlands.Algebra.HarishChandra.ChevalleyRestriction

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v i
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
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "eH" => LieEquiv.lieSubalgebraMap (R.complexCartanSubalgebra 𝔱) e𝔤
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)

open private lie_eq_complexCartanForm from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
open private mem_rootReflectionGroup from Langlands.Algebra.HarishChandra.ChevalleyRestriction

namespace RealCartanRootTriple
open private tmul_one_positive_mem_rootSpace tmul_one_negative_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed

variable {R} {α : 𝔱 →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple 𝔱 α)

/-- The coroot in exponential chart coordinates. -/
def sliceCoroot : H := eH (R.complexCartanOne P.coroot)

theorem normalized_sliceCoroot (hα : R.IsRealCartanRoot 𝔱 α) :
    IsNormalizedCoroot (R.cartanSliceForm 𝔱 α) P.sliceCoroot := by
  have h : IsNormalizedCoroot (R.complexCartanForm α) (R.complexCartanOne P.coroot) := by
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] P.positive, (1 : ℂ) ⊗ₜ[ℝ] R.daggerLie P.positive, ?_, ?_, ?_, ?_⟩
    · rw [LieModule.mem_weightSpace]
      exact lie_eq_complexCartanForm R (tmul_one_positive_mem_rootSpace P hα)
    · rw [LieModule.mem_weightSpace]
      intro x
      have he := lie_eq_complexCartanForm R (tmul_one_negative_mem_rootSpace P hα) x
      simpa [complexCartanForm] using he
    · rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, P.bracket, R.coe_complexCartanOne]
    · rw [R.complexCartanForm_one]
      exact Complex.ext (by simp [P.coroot_value]) (by simp [hα.2])
  have he : R.cartanSliceForm 𝔱 α = (R.complexCartanForm α).comp
      (eH).toLinearEquiv.symm.toLinearMap := by
    ext x
    obtain ⟨y, rfl⟩ := (eH).surjective x
    refine (R.cartanSliceForm_apply_transport 𝔱 α y).trans ?_
    exact congrArg (R.complexCartanForm α) ((eH).symm_apply_apply y).symm
  rw [he]
  exact h.map e𝔤 (eH).toLinearEquiv (fun _ => rfl)

theorem exists_sliceReflection (hα : R.IsRealCartanRoot 𝔱 α) :
    ∃ s : W, ∀ Λ, s.val Λ = Λ - Λ P.sliceCoroot • R.cartanSliceForm 𝔱 α := by
  obtain ⟨e, f, he, hf, hef, hh⟩ := P.normalized_sliceCoroot hα
  exact mem_rootReflectionGroup _ _ e f he hf hef hh

/-- Half the coroot, so that the wall form has value one. -/
def splitNormal : ↥S := (2 : ℝ)⁻¹ • (⟨P.coroot, P.coroot.property,
  R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)⟩ : ↥S)

theorem splitNormal_value : R.cartanSplitRoot 𝔱 α P.splitNormal = 1 := by
  unfold splitNormal
  rw [map_smul, smul_eq_mul]
  change (2 : ℝ)⁻¹ * (α P.coroot).re = 1
  rw [P.coroot_value]
  norm_num

end RealCartanRootTriple

/-- The exponential rate of a slice weight in the split directions. -/
def sliceSplitRate (ν : H →ₗ[ℂ] ℂ) : Module.Dual ℝ ↥S :=
  R.cartanSplitRoot 𝔱 (R.cartanSliceRestrictForm 𝔱 ν)

/-- Tangential exponent on the real root hyperplane in the full Cartan. -/
def sliceWallWeight (α : 𝔱 →ₗ[ℝ] ℂ) (ν : H →ₗ[ℂ] ℂ) :
    LinearMap.ker (Complex.reLm.comp α) →ₗ[ℝ] ℂ :=
  (R.cartanSliceRestrictForm 𝔱 ν).comp (LinearMap.ker (Complex.reLm.comp α)).subtype

namespace RealCartanRootTriple
variable {R} {α : 𝔱 →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple 𝔱 α)

theorem sliceSplitRate_normal (ν : H →ₗ[ℂ] ℂ) :
    R.sliceSplitRate ν P.splitNormal = (ν P.sliceCoroot).re / 2 := by
  unfold splitNormal
  rw [map_smul, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem sliceSplitRate_reflection (hα : R.IsRealCartanRoot 𝔱 α) (ν : H →ₗ[ℂ] ℂ) (X : ↥S) :
    R.sliceSplitRate (ν - ν P.sliceCoroot • R.cartanSliceForm 𝔱 α) X =
      R.sliceSplitRate ν X - 2 * R.cartanSplitRoot 𝔱 α X * R.sliceSplitRate ν P.splitNormal := by
  rw [P.sliceSplitRate_normal]
  let Y : 𝔱 := ⟨X.1, X.2.1⟩
  let Z := R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] Y)
  change ((ν - ν P.sliceCoroot • R.cartanSliceForm 𝔱 α) Z).re =
    (ν Z).re - 2 * (α Y).re * ((ν P.sliceCoroot).re / 2)
  have he : R.cartanSliceForm 𝔱 α Z = α Y := by
    unfold Z
    rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he, Complex.sub_re, Complex.mul_re,
    hα.2 Y]
  ring

theorem sliceSplitRate_ne_zero (hα : R.IsRealCartanRoot 𝔱 α) {ν : H →ₗ[ℂ] ℂ}
    (hν : IsRealCorootRegular ν) : R.sliceSplitRate ν P.splitNormal ≠ 0 := by
  obtain ⟨r, hr, he⟩ := hν _ _ (P.normalized_sliceCoroot hα)
  rw [P.sliceSplitRate_normal, he, Complex.ofReal_re]
  exact div_ne_zero hr two_ne_zero

private theorem slice_restrict_ext {ν μ : H →ₗ[ℂ] ℂ}
    (he : ∀ X, R.cartanSliceRestrictForm 𝔱 ν X = R.cartanSliceRestrictForm 𝔱 μ X) : ν = μ := by
  have hm : ν.comp (eH).toLinearEquiv.toLinearMap = μ.comp (eH).toLinearEquiv.toLinearMap := by
    apply R.complexCartan_ext
    exact he
  ext x
  obtain ⟨y, rfl⟩ := (eH).surjective x
  exact LinearMap.congr_fun hm y

include P in
private theorem slice_line (hα : R.IsRealCartanRoot 𝔱 α) {ν μ : H →ₗ[ℂ] ℂ}
    (hr : IsRealCorootRegular ν) (hr' : IsRealCorootRegular μ)
    (he : R.sliceWallWeight α ν = R.sliceWallWeight α μ) :
    ∃ a : ℝ, ν = μ + a • R.cartanSliceForm 𝔱 α := by
  obtain ⟨r, _, er⟩ := hr _ _ (P.normalized_sliceCoroot hα)
  obtain ⟨s, _, es⟩ := hr' _ _ (P.normalized_sliceCoroot hα)
  refine ⟨(r-s)/2, slice_restrict_ext fun X => ?_⟩
  let t := (α X).re / 2
  have hx : X - t • P.coroot ∈ LinearMap.ker (Complex.reLm.comp α) := by
    change (α (X - t • P.coroot)).re = 0
    rw [map_sub, map_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul, P.coroot_value]
    unfold t
    ring
  have hh : R.cartanSliceRestrictForm 𝔱 ν (X - t • P.coroot) =
      R.cartanSliceRestrictForm 𝔱 μ (X - t • P.coroot) :=
    LinearMap.congr_fun he ⟨_, hx⟩
  change R.cartanSliceRestrictForm 𝔱 ν P.coroot = _ at er
  change R.cartanSliceRestrictForm 𝔱 μ P.coroot = _ at es
  rw [map_sub, map_smul, map_sub, map_smul, er, es, Complex.real_smul, Complex.real_smul] at hh
  let Z := R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] X)
  change ν Z = (μ + ((r-s)/2) • R.cartanSliceForm 𝔱 α) Z
  change ν Z - (t : ℂ) * r = μ Z - (t : ℂ) * s at hh
  have hZ : R.cartanSliceForm 𝔱 α Z = (↑(α X).re : ℂ) := by
    unfold Z
    rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, one_smul]
    exact Complex.ext (by simp) (by simp [hα.2])
  rw [LinearMap.add_apply, LinearMap.smul_apply, Complex.real_smul, hZ]
  unfold t at hh
  push_cast at hh ⊢
  linear_combination hh

private theorem orbit_pair {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : LieSubalgebra ℂ L} [Fintype (rootReflectionGroup J)] (hC : IsSplitCartan J)
    {ν β : J →ₗ[ℂ] ℂ} {h : J} (hν : IsRealCorootRegular ν) (hn : IsNormalizedCoroot β h)
    (s : rootReflectionGroup J) (hs : ∀ Λ, s.val Λ = Λ - Λ h • β)
    (j k : rootReflectionGroup J) (a : ℝ) (ha : k.val ν = j.val ν + a • β) :
    k = j ∨ k = s * j := by
  obtain ⟨r, hr, er⟩ := hν.weyl hC j _ _ hn
  have hb : (s * j).val ν = j.val ν + (-r) • β := by
    change s.val (j.val ν) = _
    rw [hs, er, sub_eq_add_neg, neg_smul, Complex.coe_smul]
  let q := Complex.reLm.comp ((LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) h).restrictScalars ℝ)
  have hq : q β ≠ 0 := by
    obtain ⟨_, _, _, _, _, hv⟩ := hn
    change (β h).re ≠ 0
    rw [hv]
    norm_num
  rcases (eq_or_eq_of_cartanOrbit_line q ν _ hq j k (s*j) a (-r) (neg_ne_zero.mpr hr) ha hb) with he | he
  · exact Or.inl (hν.injective hC he)
  · exact Or.inr (hν.injective hC he)

private theorem same_wall (hα : R.IsRealCartanRoot 𝔱 α) (μ : H →ₗ[ℂ] ℂ) (z : ℂ) :
    R.sliceWallWeight α (μ - z • R.cartanSliceForm 𝔱 α) = R.sliceWallWeight α μ := by
  ext x
  have hx : α x.val = 0 := Complex.ext (show (α x.val).re = 0 from x.property) (hα.2 x.val)
  let Z := R.cartanSliceEquiv 𝔱 ((1 : ℂ) ⊗ₜ[ℝ] x.val)
  have he : R.cartanSliceForm 𝔱 α Z = 0 := by
    unfold Z
    rw [R.cartanSliceForm_apply_equiv, LinearMap.liftBaseChange_tmul, hx, smul_zero]
  change (μ - z • R.cartanSliceForm 𝔱 α) Z = μ Z
  rw [LinearMap.sub_apply, LinearMap.smul_apply, he, smul_zero, sub_zero]

set_option maxHeartbeats 800000 in
theorem sliceWallWeight_eq_iff [Fintype W] (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (hα : R.IsRealCartanRoot 𝔱 α) {ν : H →ₗ[ℂ] ℂ} (hν : IsRealCorootRegular ν)
    (s : W) (hs : ∀ Λ, s.val Λ = Λ - Λ P.sliceCoroot • R.cartanSliceForm 𝔱 α)
    (j k : W) : R.sliceWallWeight α (k.val ν) = R.sliceWallWeight α (j.val ν) ↔
      k = j ∨ k = s * j := by
  have hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  constructor
  · intro he
    obtain ⟨a, ha⟩ := P.slice_line hα (hν.weyl hC k) (hν.weyl hC j) he
    exact orbit_pair hC hν (P.normalized_sliceCoroot hα) s hs j k a ha
  · rintro (rfl | rfl)
    · rfl
    change R.sliceWallWeight α (s.val (j.val ν)) = _
    rw [hs]
    exact same_wall hα _ _

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
