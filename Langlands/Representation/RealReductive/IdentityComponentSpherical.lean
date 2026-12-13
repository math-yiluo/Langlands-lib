import Langlands.Representation.RealReductive.IwasawaWeightTransport
import Langlands.Representation.RealReductive.IdentityComponentTestFunction
import Langlands.Representation.RealReductive.IdentityComponentCompactCartan
import Langlands.Representation.RealReductive.ProductExpChart

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory
open private adjoint_mem_pSpace from Langlands.Representation.RealReductive.PositiveCartanChamber

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => RealReductiveGroup.identityComponent R
local notation "K" => R.maximalCompact
local notation "J" => RealReductiveGroup.maximalCompact S
local notation "dk" => HarishChandraSchwartz.normalizedHaar K
local notation "dj" => HarishChandraSchwartz.normalizedHaar J

/-- The maximal compact subgroup of the identity component maps into the ambient one. -/
def identityComponentCompactInclusion : J →* K where
  toFun j := ⟨((j : H) : G), (R.mem_maximalCompact_iff_dagger_mul_self _).mpr
    (((S).mem_maximalCompact_iff_dagger_mul_self _).mp j.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Restricting the length uses the same noncompact factor of the Cartan decomposition. -/
theorem cartanLength_identityComponent (x : H) : R.cartanLength x = (S).cartanLength x := by
  have hs : Function.Surjective (S).cartanMap := by
    rw [← (cartanDecomposition A H (S)).1.choose_spec]
    exact Homeomorph.surjective _
  obtain ⟨⟨j, X⟩, rfl⟩ := hs x
  let Y : R.pSpace := ⟨R.identityComponentLieEquiv X, X.property⟩
  have he : ((S).cartanMap (j, X) : G) = R.cartanMap (R.identityComponentCompactInclusion j, Y) := by
    rw [cartanMap_apply, cartanMap_apply, Subgroup.coe_mul, R.identityComponent_exp_coe]
    rfl
  rw [he, cartanLength_cartanMap, cartanLength_cartanMap]
  rfl

private theorem exists_identityComponent_weight (d : R.IwasawaCoordinates) (k : K) :
    ∃ e : (S).IwasawaCoordinates, ∀ x : H, d.iwasawaWeight ((k : G) * x) = e.iwasawaWeight x := by
  refine exists_iwasawaWeight_transport d (H).subtype k
    (fun j => (R.identityComponentCompactInclusion j).property)
    (R.identityComponentLieAlgEquiv.trans (R.adjointLie k)) ?_ ?_
  · intro X
    change R.adjoint (k : G) (R.identityComponentLieEquiv X) ∈ R.pSpace ↔
      R.identityComponentLieEquiv X ∈ R.pSpace
    refine ⟨fun h => ?_, adjoint_mem_pSpace R k⟩
    have h' := adjoint_mem_pSpace R k⁻¹ h
    rw [Subgroup.coe_inv, ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h'
    exact h'
  · intro X
    change (k : G) * ((S).exp X : G) = R.exp (R.adjoint k (R.identityComponentLieEquiv X)) * k
    rw [R.identityComponent_exp_coe, R.exp_adjoint_eq, inv_mul_cancel_right]

/-- Harish-Chandra's spherical function restricts to that of the identity component. -/
theorem sphericalXi_identityComponent (d : R.IwasawaCoordinates) (e : (S).IwasawaCoordinates)
    (x : H) : sphericalXi d (x : G) = sphericalXi e x := by
  let F : J → K → ℝ := fun j k => d.iwasawaWeight ((k : G) * (((j : H) * x : H) : G))
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    apply d.continuous_iwasawaWeight.comp
    fun_prop
  have hFi : Integrable (Function.uncurry F) (Measure.prod dj dk) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ (j : J) : (∫ k : K, F j k ∂dk) = sphericalXi d (x : G) :=
    sphericalXi_compact_mul d (R.identityComponentCompactInclusion j) x
  have hK (k : K) : (∫ j : J, F j k ∂dj) = sphericalXi e x := by
    obtain ⟨e', he⟩ := R.exists_identityComponent_weight d k
    rw [← sphericalXi_eq_of_iwasawaCoordinates e' e, sphericalXi_eq_integral_iwasawaWeight]
    exact integral_congr_ae (Filter.Eventually.of_forall fun j => he ((j : H) * x))
  calc
    sphericalXi d (x : G) = ∫ j : J, ∫ k : K, F j k ∂dk ∂dj := by simp [hJ]
    _ = ∫ k : K, ∫ j : J, F j k ∂dj ∂dk := integral_integral_swap hFi
    _ = sphericalXi e x := by simp [hK]

end Langlands.RealReductive.RealReductiveGroup
