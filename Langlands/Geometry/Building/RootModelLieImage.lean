import Langlands.Geometry.Building.RootGroupPointLie
import Langlands.GroupScheme.IntegralModel.VectorModelLieComparison
import Langlands.GroupScheme.IntegralModel.UnramifiedModelDescent
import Langlands.GroupScheme.IntegralModel.FixedFieldExtension
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof

/-! # Lie lattices of the root models of roots without higher multiples -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.LocalGalois.Separable Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- The point-to-Lie identification has Lie coordinates equal to the coordinates of the point. -/
theorem vectorLieCoordinates_vectorPointLieEquiv_rationalAffinePointsEquiv {k : Type u}
    [Field k] {U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom] {n : ℕ}
    {e : ∀ T : Over (Spec (CommRingCat.of k)),
      (T ⟶ U.X) ≃* Multiplicative (Fin n → Γ(T.left, ⊤))}
    (he : RelativeRoot.IsNaturalVectorCoordinates e) (g : rationalPoints U) :
    RelativeRoot.vectorLieCoordinates e he (CommAlgCat.of k k)
        (RelativeRoot.vectorPointLieEquiv e he (CommAlgCat.of k k)
          (Additive.ofMul (rationalAffinePointsEquiv U g))) =
      RelativeRoot.rationalCoordinateVector e g := by
  rw [RelativeRoot.vectorLieCoordinates_vectorPointLieEquiv]
  funext j
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom
    ((e _ ((ringTestSelfIso k).hom ≫ g)).toAdd j) = _
  rw [he _ _ (ringTestSelfIso k).hom]
  rfl

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

local instance rootModelLieIntegerAlgebra : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance rootModelLieIntegerTower :
    IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- **The Lie lattice of a root model from its points over the unramified integers.** If the
points of the root model `𝒰_ψ` over the integers of the maximal unramified extension form a
coordinate lattice in the base-changed weight coordinates of the root group, then the Lie lattice
of `𝒰_ψ` is the image of its integral points under the point-to-Lie identification. -/
theorem rootModelLieImage_of_coordinateLattice (hU : AffineRootGroupModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (ψ : P.affineRoots)
    (hhigh : RelativeRoot.HasNoHigherRoots P.i (P.affineRootDerivative ψ).1)
    (B : (Matrix (Fin (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).1)
      (Fin (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).1)
      (inertiaFixedField F))ˣ)
    (hB : ∀ g, g ∈ (P.affineRootModel hU hP ψ).baseChangeUnramified.integralPoints ↔
      ∃ c : Fin (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).1 →
          fixedFieldIntegers F,
        RelativeRoot.rationalCoordinateVector
            (RelativeRoot.vectorBaseChangeCoordinates
              (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).2.1
              (inertiaFixedField F)) g =
          (B : Matrix _ _ (inertiaFixedField F)) *ᵥ
            (algebraMap (fixedFieldIntegers F) (inertiaFixedField F) ∘ c)) :
    P.RootModelLieImage hU hP ψ hhigh := by
  have he := (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).2.2.1
  ext X
  rw [SetLike.mem_coe, IntegralModel.mem_lieLattice_iff_rationalCoordinateVector
    (fixedFieldIntegers F) (inertiaFixedField F) he
    IntegralModel.unramifiedIntegerRange_intersection
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    (P.affineRootModel hU hP ψ) (P.affineRootModel_isSmooth hU hP ψ) B hB X]
  constructor
  · rintro ⟨g, hg, hX⟩
    refine ⟨g, hg, ?_⟩
    apply (RelativeRoot.vectorLieCoordinates
      (P.rootGroupWeightCoordinates (P.affineRootDerivative ψ) hhigh).2.1 he
      (CommAlgCat.of F F)).injective
    rw [hX]
    exact vectorLieCoordinates_vectorPointLieEquiv_rationalAffinePointsEquiv he g
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, vectorLieCoordinates_vectorPointLieEquiv_rationalAffinePointsEquiv he g⟩

end ParahoricBuildingData

end Langlands.Geometry.Building
