import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.ProperLowerShriek
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Finite
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelEquivalenceFunctoriality

/-!
# Cohomology sheaves of a finite direct image

For a finite morphism `f : Y → X` of separated schemes of finite type over a field `k` and a
bounded constructible `ℓ`-adic complex `K` on `Y`, the direct image with compact support `f_!`
is the derived direct image `Rf_*` (a finite morphism is proper), and the direct image `f_*` of
pro-étale sheaves of modules is exact, so `Rf_* = f_*` degreewise. Hence the cohomology sheaves
of `f_! K` are the direct images of those of `K`: `𝓗^i(f_! K) ≅ f_* 𝓗^i(K)`
(`curveCohomologySheafFiniteLowerShriekIso`). This is the exactness of `f_*` used by Raynaud,
Séminaire Bourbaki 286, §4, proof of Lemme 1 (printed p. 134): `R^q f_* A' = 0` for `q > 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option synthInstance.maxHeartbeats 400000 in
/-- **The cohomology sheaves of a finite direct image.** For a finite morphism `f : Y → X` of
separated schemes of finite type over `k` and a bounded constructible complex `K` on `Y`,
`𝓗^i(f_! K) ≅ f_* 𝓗^i(K)` as `ℓ`-adic sheaves on `X`. -/
def curveCohomologySheafFiniteLowerShriekIso (f : Y ⟶ X) [IsFinite f.left]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    curveCohomologySheaf ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) i ≅
      (f.left)_*ᵃ[ℓ].obj (curveCohomologySheaf ℓ Y.left K i) := by
  have : LocallyOfFinitePresentation f.left := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : LocallyOfFiniteType (f.left ≫ X.hom) := by rw [Over.w f]; infer_instance
    have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp f.left X.hom
    infer_instance
  let G := CondensedRing.lowerStar (Profinite.padicAlgClRingObj ℓ) f.left
  have := CondensedRing.preservesFiniteColimits_lowerStar_of_isFinite
    (Profinite.padicAlgClRingObj ℓ) f.left
  exact (adicSheafEquivCondensedMod ℓ X.left).inverse.mapIso
      ((DerivedCategory.homologyFunctor _ i).mapIso
        ((boundedConstructible _).ι.mapIso
            ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ f).app K) ≪≫
          (boundedConstructibleLowerStarCompatibility ℓ f).app K ≪≫
          G.rightDerivedFunctorIsoMapDerivedCategory.app K.obj) ≪≫
        (G.mapDerivedCategoryHomologyFunctorIso i).symm.app K.obj) ≪≫
    (condensedModInverseCompAdicLowerStarIso ℓ f.left).symm.app _

end Langlands.Henniart.Laumon
