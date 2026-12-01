import Langlands.AbelianScheme.PoincareTensorClass
import Langlands.AbelianScheme.CrossCupInjective
import Langlands.AbelianScheme.ArtinianDeRhamRefinement
import Langlands.AbelianScheme.ArtinianHodgeInversionCover
import Langlands.AbelianScheme.RefinedProjectionPullback
import Langlands.AlgebraicGeometry.AffineDeRhamCrossCupNaturality

/-! # The Poincaré tensor on arbitrary covers: uniqueness and existence -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AffineCechDeRham

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (A : AbelianScheme (Spec (CommRingCat.of R)))
variable (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
variable (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (evaluationA : Langlands.Scheme.Modules.tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
  structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
variable (stability : PicardZeroPullbackStatement.{u})
variable (composition : PullbackTensorCompositionStatement.{u})
variable (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
variable (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
variable (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
variable (symmetry : PullbackTensorSymmetryStatement.{u})

local notation "DA" => dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
  evaluationA stability composition unitCoherence associativity comparison symmetry

variable (U : Scheme.AffineOpenCover.{u} A.X.left)
  (V : Scheme.AffineOpenCover.{u} (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA evaluationA stability composition unitCoherence associativity comparison symmetry).X.left)
  [Finite U.I₀] [Finite V.I₀]

local notation "hP" => abelianProductIsPullback A (DA)
local notation "W" => productAffineCover (hP) U V
set_option quotPrecheck false in
local notation "πPr" => (A.X ⊗ (DA).X).hom
set_option quotPrecheck false in
local notation "κ" => crossCupH1 (πP := πPr) rfl (hP) U V
set_option quotPrecheck false in
local notation "𝒫" => poincareOnProduct preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry

/-- On arbitrary finite affine covers there is at most one tensor whose cross
cup product refines to the first Chern class of the Poincaré bundle. -/
theorem poincareTensor_unique (s₁ s₂ : H1 A.X.hom U ⊗[R] H1 (DA).X.hom V)
    (h₁ : RefinesToFirstChern (πPr) (W) (𝒫) (κ s₁))
    (h₂ : RefinesToFirstChern (πPr) (W) (𝒫) (κ s₂)) : s₁ = s₂ :=
  crossCupH1_firstChern_unique A (DA) U V (𝒫) s₁ s₂ h₁ h₂

set_option maxHeartbeats 1000000 in
/-- On arbitrary finite affine covers there is a tensor whose cross cup product
refines to the first Chern class of the Poincaré bundle. -/
theorem exists_poincareTensor :
    ∃ t : H1 A.X.hom U ⊗[R] H1 (DA).X.hom V, RefinesToFirstChern (πPr) (W) (𝒫) (κ t) := by
  obtain ⟨n, hn, ⟨E⟩⟩ := exists_abelianProductFrame A (DA)
  let U₀ := inversionCover A U
  let V₀ := inversionCover (DA) V
  obtain ⟨t₀, V₁, hV₁, ρ, hρ, e, he⟩ := exists_crossCupH1_poincareFirstChernClass preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U₀ V₀
    (swapChart U ι[A.X].left) (doubledCover_le_preimage U ι[A.X].left (inversion_left_sq A))
    (swapChart V ι[(DA).X].left) (doubledCover_le_preimage V ι[(DA).X].left (inversion_left_sq (DA)))
    (swapChart_swapChart U ι[A.X].left) (swapChart_swapChart V ι[(DA).X].left)
  have h₀ : RefinesToFirstChern (πPr) (productAffineCover (hP) U₀ V₀) (𝒫)
      (crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ t₀) := ⟨V₁, hV₁, ρ, hρ, e, he⟩
  have hr := RefinesToFirstChern.refine (πPr) E (productAffineCover (hP) U₀ V₀) (W) (𝒫)
    (Prod.map (inversionOriginalChart A U) (inversionOriginalChart (DA) V))
    (productAffineCover_refine (hP) U₀ V₀ U V (inversionOriginalChart A U) (fun _ => le_rfl)
      (inversionOriginalChart (DA) V) (fun _ => le_rfl)) h₀
  have k := refinementH2_crossCupH1 (πP := πPr) rfl (hP) U₀ V₀ U V
    (inversionOriginalChart A U) (fun _ => le_rfl) (inversionOriginalChart (DA) V)
    (fun _ => le_rfl) t₀
  exact ⟨_, (congrArg (RefinesToFirstChern (πPr) (W) (𝒫)) k).mp hr⟩

end Langlands.AbelianScheme
