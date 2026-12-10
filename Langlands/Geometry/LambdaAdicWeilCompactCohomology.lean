import Langlands.Geometry.LambdaAdicWeilDerivedLinearSections

/-! # The cohomology carrier for a proper geometric fibre -/

noncomputable section

namespace Langlands.Geometry.LambdaAdicWeilSheaf

open _root_.AlgebraicGeometry CategoryTheory
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization

universe u

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

section Proper

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- Proper compactly supported cohomology is obtained by taking the grade of ordinary derived
pushforward to the point. -/
def compactCohomologyIsoOrdinaryPointGrade (X : SeparatedFiniteType k) [IsProper X.base.hom]
    (i : ℤ) :
    proEtaleCohomology ℓ X i ≅ (boundedConstructible (rationalRing ℓ X.base.left)).ι ⋙
      (lowerStar Λ (toPoint X.base).left).rightDerivedFunctor ⋙ gradedHom ℓ k (-i) :=
  Functor.isoWhiskerRight (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ
    (toPoint X.base)) (pointGrade ℓ k i) ≪≫
  Functor.isoWhiskerRight (boundedConstructibleLowerStarCompatibility ℓ (toPoint X.base))
    (gradedHom ℓ k (-i))

/-- The proper comparison on cohomology is obtained by taking the grade of the underlying
comparison morphism at the point. -/
theorem compactCohomologyIsoOrdinaryPointGrade_hom (X : SeparatedFiniteType k) [IsProper X.base.hom]
    (i : ℤ) (K : Realized ℓ X.base.left) :
    (compactCohomologyIsoOrdinaryPointGrade ℓ X i).hom.app K =
      (gradedHom ℓ k (-i)).map
        (((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (toPoint X.base)).hom.app K).hom) := by
  let G := gradedHom ℓ k (-i)
  change G.map _ ≫ G.map (𝟙 _) = G.map _
  rw [G.map_id, Category.comp_id]
  rfl

end Proper

section Fibre

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] {X₀ : Scheme.{u}} [X₀.Over (Spec (.of k))]
  [LocallyOfFiniteType (X₀ ↘ Spec (.of k))] [QuasiCompact (X₀ ↘ Spec (.of k))]
  [IsSeparated (X₀ ↘ Spec (.of k))] [IsProper (geometricFibre k X₀).base.hom]

local notation "Xbar" => geometricFibre k X₀
set_option quotPrecheck false in
local notation "π" => (toPoint (SeparatedFiniteType.base Xbar)).left

/-- On a proper geometric fibre the compactly supported cohomology of the degree-zero condensed
carrier is the cohomology of derived adic global sections. -/
def compactCohomologyIsoAdic (F : WeilSheaf k ℓ X₀)
    (hF : IsConstructibleModuleObject (rationalRing ℓ (geometricFibre k X₀).base.left)
      (condensedCarrier F)) (i : ℤ) :
    (proEtaleCohomology ℓ Xbar i).obj (derivedCarrier F hF) ≅
      (DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
        WeilCoefficients.toModuleCat ℓ).obj (adicWeilSections F) :=
  (compactCohomologyIsoOrdinaryPointGrade ℓ Xbar i).app (derivedCarrier F hF) ≪≫
    (gradedHomIsoLinearSections ℓ (AlgebraicClosure k) i).app _ ≪≫
    (DerivedCategory.homologyFunctor (WeilCoefficients.{u} ℓ) i ⋙
      WeilCoefficients.toModuleCat ℓ).mapIso
        (((adicSectionsSingleIsoPoint ℓ (AlgebraicClosure k) π).app F.obj.carrier).symm)

end Fibre

end Langlands.Geometry.LambdaAdicWeilSheaf
