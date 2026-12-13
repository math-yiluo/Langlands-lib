import Langlands.Representation.RealReductive.RealCartanWallAction
import Langlands.Representation.RealReductive.TranslatedCartanChamber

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
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
open Filter
variable {R} {ι : Type i} {𝔟 : LieSubalgebra ℝ R.lieAlgebra}
local notation "D" => (H →ₗ[ℂ] ℂ)

/-- An oriented family of real walls with an interior direction and
nonpositive off-diagonal evaluations on the corresponding normals. -/
structure IsRealWallChamber (α : ι → 𝔱 →ₗ[ℝ] ℂ)
    (P : ∀ i, R.RealCartanRootTriple 𝔱 (α i)) : Prop where
  real : ∀ i, R.IsRealCartanRoot 𝔱 (α i)
  cross : ∀ i j, i ≠ j → R.cartanSplitRoot 𝔱 (α j) (P i).splitNormal ≤ 0
  interior : ∃ X, ∀ i, 0 < R.cartanSplitRoot 𝔱 (α i) X

variable {α : ι → 𝔱 →ₗ[ℝ] ℂ} {P : ∀ i, R.RealCartanRootTriple 𝔱 (α i)}

private theorem seedRate_ne_zero (h𝔟 : R.IsCompactCartan 𝔟) (h𝔱 : R.IsThetaStableCartan 𝔱)
    {ν μ : D} (hν : IsRealCorootRegular ν) (hm : R.sliceSplitRate μ ≠ 0) :
    R.sliceSplitRate ν ≠ 0 := by
  have hn : ¬ R.IsCompactCartan 𝔱 := by
    intro hc
    apply hm
    ext X
    have hx : X = 0 := Subtype.ext <| (Submodule.disjoint_def.1
      R.isCompl_realKAlgebra_pSpace.disjoint) X.val (hc.2 X.property.1) X.property.2
    rw [hx, map_zero, LinearMap.zero_apply]
  obtain ⟨β, hb⟩ := R.exists_realCartanRoot_of_not_compact h𝔟 h𝔱 hn
  obtain ⟨Q⟩ := R.nonempty_realCartanRootTriple h𝔱 hb
  exact fun e => Q.sliceSplitRate_ne_zero hb hν (by rw [e, LinearMap.zero_apply])

private theorem reflect_rate (hc : R.IsRealWallChamber α P) (s : ι → W)
    (hs : ∀ i Λ, (s i).val Λ = Λ - Λ (P i).sliceCoroot • R.cartanSliceForm 𝔱 (α i))
    (ν : D) (i : ι) (w : W) (X : ↥S) :
    R.sliceSplitRate ((s i * w).val ν) X = R.sliceSplitRate (w.val ν) X -
      2 * R.cartanSplitRoot 𝔱 (α i) X * R.sliceSplitRate (w.val ν) (P i).splitNormal := by
  change R.sliceSplitRate ((s i).val (w.val ν)) X = _
  rw [hs]
  exact (P i).sliceSplitRate_reflection (hc.real i) _ _

set_option maxHeartbeats 800000 in
theorem IsRealWallChamber.translation [Finite W] (hc : R.IsRealWallChamber α P)
    (h𝔟 : R.IsCompactCartan 𝔟) (h𝔱 : R.IsThetaStableCartan 𝔱)
    {ν μ : D} (hν : IsRealCorootRegular ν)
    (hsign : ∀ w : W, ∀ β h, IsNormalizedCoroot β h → (w.val ν h).re < 0 → (w.val μ h).re ≤ 0)
    (s : ι → W)
    (hs : ∀ i Λ, (s i).val Λ = Λ - Λ (P i).sliceCoroot • R.cartanSliceForm 𝔱 (α i)) :
    CartanChamberTranslation (fun i => R.cartanSplitRoot 𝔱 (α i)) (fun i => (P i).splitNormal)
      (fun i w => s i * w) (fun w : W => R.sliceSplitRate (w.val ν))
      (fun w : W => R.sliceSplitRate (w.val μ)) := by
  refine ⟨fun i => (P i).splitNormal_value, hc.cross, hc.interior, ?_,
    reflect_rate hc s hs ν, reflect_rate hc s hs μ, ?_⟩
  · intro w hw
    have hr := hν.weyl (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1) w
    exact exists_positive_cartanWallOrbit (fun i => R.cartanSplitRoot 𝔱 (α i))
      (fun i => (P i).splitNormal) (fun i w => s i * w) (fun w : W => R.sliceSplitRate (w.val ν))
      (reflect_rate hc s hs ν) w (fun i => (P i).sliceSplitRate_ne_zero (hc.real i) hr)
      (seedRate_ne_zero h𝔟 h𝔱 hr hw)
  · intro i w h
    rw [(P i).sliceSplitRate_normal] at h ⊢
    exact div_nonpos_of_nonpos_of_nonneg
      (hsign w _ _ ((P i).normalized_sliceCoroot (hc.real i)) (by linarith)) (by norm_num)

open RealCartanRootTriple
open private slice_restrict_ext from
  Langlands.Representation.RealReductive.RealCartanWallAction

theorem cartanSliceRestrictForm_injective : Function.Injective (R.cartanSliceRestrictForm 𝔱) := by
  intro ν μ he
  exact slice_restrict_ext (LinearMap.congr_fun he)

/-- The inclusion of the split directions in the full Cartan. -/
def splitCartanInclusion (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : ↥(𝔱.toSubmodule ⊓ R.pSpace) →ₗ[ℝ] 𝔱 :=
  Submodule.inclusion (show 𝔱.toSubmodule ⊓ R.pSpace ≤ 𝔱.toSubmodule from inf_le_left)

local notation "V" => R.splitCartanInclusion 𝔱

/-- Polynomial growth of the exponential numerator along every chamber ray,
with base points in a nonempty open subset which may depend on the ray. -/
def HasChamberRayGrowth [Fintype W] (α : ι → 𝔱 →ₗ[ℝ] ℂ) (ν : D) (c : W → ℂ) : Prop :=
  ∀ Y : ↥S, (∀ i, 0 ≤ R.cartanSplitRoot 𝔱 (α i) Y) → ∃ U : Set 𝔱, IsOpen U ∧ U.Nonempty ∧
    ∀ x ∈ U, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖∑ k, c k * Complex.exp (R.cartanSliceRestrictForm 𝔱 (k.val ν) (x + t • V Y))‖ ≤ C * t ^ n

/-- The normal derivative at a real wall, expressed in the coordinates
of a fixed Weyl orbit. -/
def sliceWallDerivative [Fintype W] {β : 𝔱 →ₗ[ℝ] ℂ} (Q : R.RealCartanRootTriple 𝔱 β)
    (ν : D) (c : W → ℂ) : LinearMap.ker (Complex.reLm.comp β) → ℂ :=
  schmidCartanNormalDerivative (fun w : W => R.sliceSplitRate (w.val ν) Q.splitNormal)
    (fun w => R.sliceWallWeight β (w.val ν)) c

set_option maxHeartbeats 1500000 in
theorem IsRealWallChamber.nonpos [Fintype W] (hc : R.IsRealWallChamber α P)
    (h𝔟 : R.IsCompactCartan 𝔟) (h𝔱 : R.IsThetaStableCartan 𝔱)
    {ν μ : D} (hν : IsRealCorootRegular ν)
    (hsign : ∀ w : W, ∀ β h, IsNormalizedCoroot β h → (w.val ν h).re < 0 → (w.val μ h).re ≤ 0)
    (c : W → ℂ) (d : ι → W → ℂ) (hg : R.HasChamberRayGrowth α ν c)
    (hb : ∀ i, ∃ U, IsOpen U ∧ Set.Nonempty U ∧ Set.EqOn (R.sliceWallDerivative (P i) ν c)
      (R.sliceWallDerivative (P i) ν (d i)) U)
    (ha : ∀ i w, d i w ≠ 0 → ∀ X, (∀ j, 0 ≤ R.cartanSplitRoot 𝔱 (α j) X) →
      R.cartanSplitRoot 𝔱 (α i) X = 0 → R.sliceSplitRate (w.val μ) X ≤ 0)
    (w : W) (hw : c w ≠ 0) (Y : ↥S) (hY : ∀ i, 0 ≤ R.cartanSplitRoot 𝔱 (α i) Y) :
    R.sliceSplitRate (w.val μ) Y ≤ 0 := by
  choose s hs using fun i => (P i).exists_sliceReflection (hc.real i)
  have hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1
  refine translatedCartanRate_nonpos_of_normalDerivatives
    (fun i => R.cartanSplitRoot 𝔱 (α i)) (fun i => (P i).splitNormal) (fun i w => s i * w)
    (fun w : W => R.sliceSplitRate (w.val ν)) (fun w => R.sliceSplitRate (w.val μ)) c
    (hc.translation h𝔟 h𝔱 hν hsign s hs) V (fun w => R.cartanSliceRestrictForm 𝔱 (w.val ν))
    ?_ (fun _ _ => rfl) hg (fun i => ↥(LinearMap.ker (Complex.reLm.comp (α i))))
    (fun i w => R.sliceWallWeight (α i) (w.val ν)) d ?_ ?_ hb ha w hw Y hY
  · exact R.cartanSliceRestrictForm_injective.comp (hν.injective hC)
  · exact fun i k => (P i).sliceSplitRate_ne_zero (hc.real i) (hν.weyl hC k)
  · exact fun i => (P i).sliceWallWeight_eq_iff h𝔱.1 (hc.real i) hν (s i) (hs i)

end Langlands.RealReductive.RealReductiveGroup
