import Langlands.AbelianScheme.PoincareProductInversion
import Langlands.AbelianScheme.InvariantRelativeDifferentials
import Langlands.AlgebraicGeometry.AffineCechDeRhamOddChern
import Langlands.AlgebraicGeometry.AffineDeRhamProductPullback

/-! # The odd first Chern class of the Poincaré bundle on the product cover -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.AffineCechDeRham

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
variable {R : Type u} [CommRing R] [IsLocalRing R] (A : AbelianScheme (Spec (CommRingCat.of R)))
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
  (α : U.I₀ → U.I₀) (hα : ∀ i, coverOpens U i ≤ (GrpObj.inv (X := A.X)).left ⁻¹ᵁ coverOpens U (α i))
  (β : V.I₀ → V.I₀)
  (hβ : ∀ i, coverOpens V i ≤ (GrpObj.inv (X := (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA evaluationA stability composition unitCoherence associativity comparison symmetry).X)).left ⁻¹ᵁ coverOpens V (β i))
  (ha : Function.Involutive α) (hb : Function.Involutive β)

local notation "hP" => abelianProductIsPullback A (DA)
local notation "W" => productAffineCover (hP) U V
set_option quotPrecheck false in
local notation "σA" => (firstFactorInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry).left
set_option quotPrecheck false in
local notation "σD" => (dualFactorInversion preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry).left

omit [IsLocalRing R] [Finite U.I₀] [Finite V.I₀] in
include hα in
/-- The inversion of the first factor maps product charts into product charts. -/
lemma firstFactorInversion_chart (ij : U.I₀ × V.I₀) :
    coverOpens (W) ij ≤ σA ⁻¹ᵁ coverOpens (W) (Prod.map α id ij) :=
  productAffineCover_le_preimage (hP) (hP) U V U V (GrpObj.inv (X := A.X)).left α hα (𝟙 _) id
    (fun _ => le_rfl) (σA)
    (congrArg (fun φ => φ.left) (firstFactorInversion_fst preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry))
    ((congrArg (fun φ => φ.left) (firstFactorInversion_snd preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)).trans (Category.comp_id _).symm) ij

omit [IsLocalRing R] [Finite U.I₀] [Finite V.I₀] in
include hβ in
/-- The inversion of the dual factor maps product charts into product charts. -/
lemma dualFactorInversion_chart (ij : U.I₀ × V.I₀) :
    coverOpens (W) ij ≤ σD ⁻¹ᵁ coverOpens (W) (Prod.map id β ij) :=
  productAffineCover_le_preimage (hP) (hP) U V U V (𝟙 _) id
    (fun _ => le_rfl) (GrpObj.inv (X := (DA).X)).left β hβ (σD)
    ((congrArg (fun φ => φ.left) (dualFactorInversion_fst preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)).trans (Category.comp_id _).symm)
    (congrArg (fun φ => φ.left) (dualFactorInversion_snd preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)) ij

set_option quotPrecheck false in
local notation "𝒫" => poincareOnProduct preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry
set_option quotPrecheck false in
local notation "πP" => (A.X ⊗ (DA).X).hom

set_option maxHeartbeats 2000000 in
include ha hb in
/-- The first Chern class of the Poincaré bundle, computed on the product of
two covers stable under the inversions with involutive chart assignments, is
odd under both inversions. -/
theorem exists_odd_poincareFirstChernClass :
    ∃ (c : H2 (πP) (W)) (V' : Scheme.AffineOpenCover.{u} (A.X ⊗ (DA).X).left) (_ : Finite V'.I₀)
      (ρ : V'.I₀ → (W).I₀) (hρ : ∀ i, coverOpens V' i ≤ coverOpens (W) (ρ i))
      (e : CoverTrivialization V' (𝒫)),
      refinementH2 (πP) (W) V' ρ hρ c = firstChernClass (πP) V' (𝒫) e ∧
      exteriorCechH2Pullback (U := W) (V := W) (σA) (Over.w _) (Prod.map α id)
        (firstFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα) c = -c ∧
      exteriorCechH2Pullback (U := W) (V := W) (σD) (Over.w _) (Prod.map id β)
        (dualFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) c = -c := by
  have : CompactSpace (A.X ⊗ (DA).X).left :=
    QuasiCompact.compactSpace_of_compactSpace (πP)
  obtain ⟨κ, hκ, ⟨E⟩⟩ : ∃ κ : Type u, Finite κ ∧ Nonempty
      (SheafOfModules.free (R := (A.X ⊗ (DA).X).left.ringCatSheaf) κ ≅
        Langlands.Scheme.relativeDifferentials (πP)) :=
    exists_finiteFreeRelativeDifferentials (prod A (DA))
  have h₁ : σA ≫ σA = 𝟙 _ :=
    congrArg (fun φ => φ.left) (firstFactorInversion_involutive preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)
  have h₂ : σD ≫ σD = 𝟙 _ :=
    congrArg (fun φ => φ.left) (dualFactorInversion_involutive preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)
  have h₁₂ : σA ≫ σD = σD ≫ σA :=
    congrArg (fun φ => φ.left) (firstFactorInversion_comm preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry)
  have hτ₁ : Function.Involutive (Prod.map α (id : V.I₀ → V.I₀)) := fun ij => by
    simp only [Prod.map, ha ij.1, id_eq]
  have hτ₂ : Function.Involutive (Prod.map (id : U.I₀ → U.I₀) β) := fun ij => by
    simp only [Prod.map, hb ij.2, id_eq]
  have hτ₁₂ : Prod.map α (id : V.I₀ → V.I₀) ∘ Prod.map (id : U.I₀ → U.I₀) β =
      Prod.map id β ∘ Prod.map α id := rfl
  obtain ⟨i₁⟩ := nonempty_firstFactorInversion_tensor_iso preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry
  obtain ⟨i₂⟩ := nonempty_dualFactorInversion_tensor_iso preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry
  exact exists_odd_firstChernClass (πP) E (W) (σA) (σD) (Over.w _) (Over.w _) h₁ h₂ h₁₂
    (Prod.map α id) (Prod.map id β) hτ₁ hτ₂ hτ₁₂
    (firstFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V α hα)
    (dualFactorInversion_chart preservation A hA geometryA MA evaluationA stability composition unitCoherence associativity comparison symmetry U V β hβ) (𝒫)
    ⟨(LineBundle.forget _).mapIso i₁⟩ ⟨(LineBundle.forget _).mapIso i₂⟩

end Langlands.AbelianScheme
