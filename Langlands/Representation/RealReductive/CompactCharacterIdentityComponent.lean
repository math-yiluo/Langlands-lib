import Langlands.Representation.RealReductive.CompactNormalizerSection
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentCharacter
import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula
import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentRoots
import Langlands.Representation.RealReductive.CompactCartanSplitCenter

/-! # Connected character values in the full compact Cartan sum -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive
namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {t : LieSubalgebra ℝ R.lieAlgebra}
variable (ht : R.IsCompactCartan t)
local notation "D" => R.identityComponent
local notation "B" => R.identityComponentCartan t
local notation "e" => R.cartanEquivFromIdentityComponent t
local notation "ht₁" => R.isCompactCartan_identityComponentCartan t ht
local notation "W" => R.identityComponentCompactWeylEquiv t
local notation "H" => Subgroup.connectedComponentOfOne G

/-- Pullback of forms along the Cartan identification with the identity component. -/
def connectedCartanForm (t : LieSubalgebra ℝ R.lieAlgebra) :
    (t →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (R.identityComponentCartan t →ₗ[ℝ] ℂ) :=
  (R.cartanEquivFromIdentityComponent t).symm.toLinearEquiv.arrowCongr (LinearEquiv.refl ℝ ℂ)
local notation "F" => connectedCartanForm t

theorem connectedCartanForm_apply (α : t →ₗ[ℝ] ℂ) (y : B) : F α y = α (e y) := rfl

theorem isPositiveSystem_connectedCartanForm {Δ : Set (t →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem t Δ) :
    (D).IsPositiveSystem B (F '' Δ) := by
  obtain ⟨X,hX,rfl⟩ := hΔ
  refine ⟨(e).symm X, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α,rfl⟩ := (F).surjective β
    simpa only [connectedCartanForm_apply, LieEquiv.apply_symm_apply] using
      hX α ((R.isRoot_identityComponentCartan_iff t α).mp hβ)
  · ext β
    obtain ⟨α,rfl⟩ := (F).surjective β
    have hr : (D).IsRoot B (F α) ↔ R.IsRoot t α := R.isRoot_identityComponentCartan_iff t α
    simp [Set.mem_image, (F).injective.eq_iff, positiveRootsOf, hr, connectedCartanForm_apply]

theorem discreteSeriesWeylInverse_connected (j : (D).compactWeylGroup B) (y : B) :
    e (discreteSeriesWeylInverse ht₁ j y) = discreteSeriesWeylInverse ht (W j) (e y) := by
  obtain ⟨n,rfl⟩ := QuotientGroup.mk_surjective j
  apply Subtype.ext
  change R.identityComponentLieAlgEquiv (discreteSeriesWeylInverse ht₁ (QuotientGroup.mk n) y) = _
  rw [R.identityComponentCompactWeylEquiv_mk, coe_discreteSeriesWeylInverse_mk,
    coe_discreteSeriesWeylInverse_mk, R.identityComponentLieAlgEquiv_adjoint]
  rfl

variable (S : Finset (t →ₗ[ℝ] ℂ)) (lam : t →ₗ[ℝ] ℂ)

theorem normalizedCompactCharacterTerm_connected (y : B) :
    normalizedCompactCharacterTerm (S.image F) (F lam) y = normalizedCompactCharacterTerm S lam (e y) := by
  have he : (↑(S.image F) : Set (B →ₗ[ℝ] ℂ)) =
      (·.comp (e).toLinearEquiv.toLinearMap) '' (S : Set (t →ₗ[ℝ] ℂ)) := by
    rw [Finset.coe_image]
    rfl
  rw [normalizedCompactCharacterTerm, normalizedCompactCharacterTerm, he,
    rho_image_comp_of_surjective (e).toLinearEquiv.toLinearMap (e).surjective, Finset.prod_image (F).injective.injOn]
  rfl

theorem compactCharacterWeylSum_connected (y : B) :
    compactCharacterWeylSum ht₁ (S.image F) (F lam) y = compactCharacterWeylSum ht S lam (e y) := by
  rw [compactCharacterWeylSum, compactCharacterWeylSum, R.finrank_identityComponent_pSpace,
    R.finrank_identityComponent_lieSplitComponent]
  simp_rw [normalizedCompactCharacterTerm_connected, discreteSeriesWeylInverse_connected ht]
  exact congrArg _ (finsum_comp_equiv (W).toEquiv
    (f := fun j => normalizedCompactCharacterTerm S lam (discreteSeriesWeylInverse ht j (e y))))

variable (θ : Subgroup.connectedComponentOfOne G → ℂ) (hs : R.IsPositiveSystem t (S : Set (t →ₗ[ℝ] ℂ)))
  (hθ : R.identityComponent.IsCompactCartanCharacterFormula (R.identityComponentCartan t)
    (connectedCartanForm t lam) (connectedCartanForm t '' (S : Set (t →ₗ[ℝ] ℂ))) (fun z => θ z.val))

include hs hθ in
set_option maxHeartbeats 1200000 in
theorem compactCharacterWeylSum_eq_connected (x : t) (g : H)
    (hx : R.exp x = (g : G)) (hr : R.IsRegular (g : G)) :
    compactCharacterWeylSum ht S lam x = (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) * θ g := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have h₀ := (D).zeroGroup_eq_top_of_isCompactCartan ht₁
  let a : (D).zeroGroup := ⟨g, by rw [h₀]; trivial⟩
  have he : (D).exp ((e).symm x : (D).lieAlgebra) = (a : H) := by
    apply Subtype.ext
    rw [R.coe_identityComponent_exp]
    exact hx
  have hp : (D).IsPositiveSystem B (↑(S.image F) : Set _) := by
    rw [Finset.coe_image]
    exact isPositiveSystem_connectedCartanForm hs
  have hf : (D).IsCompactCartanCharacterFormula B (F lam) (↑(S.image F) : Set _) (fun z => θ z.val) := by
    simpa only [Finset.coe_image] using hθ
  rw [← (e).apply_symm_apply x, ← compactCharacterWeylSum_connected ht,
    ← R.weylDiscriminant_identityComponent]
  exact (normalized_eq_compactCharacterWeylSum ht₁ h₀ hp (lam := F lam)
    (Θ := fun z => θ z.val) hf a ((e).symm x) he
    ((R.isRegular_identityComponent_iff g).mpr hr)).symm

variable {U : Subgroup G} [U.Normal] (hU : Subgroup.connectedComponentOfOne G ≤ U)
local notation "r" => compactNormalizerRep ht hU

include hs hθ in
set_option maxHeartbeats 1500000 in
theorem fullCompactCharacterSum_eq_connected [Finite (G ⧸ U)] [hn : (Subgroup.connectedComponentOfOne G).Normal]
    (hu : ∀ g ∈ U, ∃ m ∈ H, ∀ x : t, R.adjoint g x = R.adjoint m x)
    (hc : ∀ g : G, (∀ x : t, R.adjoint g x = x) → g ∈ U)
    (x : t) (g : H) (hx : R.exp x = (g : G)) (hr : R.IsRegular (g : G)) :
    R.fullCompactCharacterSum t S lam x = (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) *
      ∑ᶠ q, θ ((normalSubgroupConjugation H (r q)).symm g) := by
  have ha := fun q : G ⧸ U => (compactNormalizerRep_spec ht hU q).2.2
  rw [fullCompactCharacterSum_eq_sum ht r (fun q => (compactNormalizerRep_spec ht hU q).1)
    (fun q => (compactNormalizerRep_spec ht hU q).2.1) ha hU hu hc]
  let := Fintype.ofFinite (G ⧸ U)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  let a := (normalSubgroupConjugation H (r q)).symm g
  have he : R.exp ((R.cartanConjLieEquiv (ha q)).symm x : R.lieAlgebra) = (a : G) := by
    rw [R.coe_cartanConjLieEquiv_symm, R.exp_adjoint_eq, hx, inv_inv]
    exact (normalSubgroupConjugation_symm_coe H (r q) g).symm
  have hd : R.weylDiscriminant (a : G) = R.weylDiscriminant (g : G) := by
    unfold a
    rw [normalSubgroupConjugation_symm_coe]
    simpa only [inv_inv] using R.weylDiscriminant_mul_conj (r q)⁻¹ (g : G)
  have hreg : R.IsRegular (a : G) := by unfold IsRegular; rw [hd]; exact hr
  rw [compactCharacterWeylSum_eq_connected ht S lam θ hs hθ _ a he hreg, hd]

end RealReductiveGroup
end Langlands.RealReductive
