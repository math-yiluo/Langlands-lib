import Langlands.GroupScheme.IdentityComponentRationalQuotient
import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.RelativeIdentityComponent
import Mathlib.RingTheory.Henselian

/-! # Integral sections and components of the special fibre -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace HenselianComponents

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  (G : GroupScheme (Spec (CommRingCat.of R)))

scoped instance smoothFibre [Smooth G.X.hom] : Smooth ((baseChange (Spec.algebraMap R K)).obj G).X.hom :=
  inferInstanceAs (Smooth (pullback.snd G.X.hom (Spec.algebraMap R K)))

scoped instance affineFibre [IsAffineHom G.X.hom] :
    IsAffineHom ((baseChange (Spec.algebraMap R K)).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (Spec.algebraMap R K)))

end HenselianComponents

open scoped HenselianComponents
open IdentityComponent

/-- Reduction followed by projection to the components represented by rational points. -/
def reductionComponent {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    rationalPoints G →* RationalComponentQuotient ((baseChange (Spec.algebraMap R K)).obj G) :=
  (rationalComponentProjection _).comp (baseChangeSectionHom (Spec.algebraMap R K) G)

/-- The reduction map to special-fibre components is surjective with kernel the
integral sections of the relative identity component. On a connected field fibre
the same inclusion becomes an isomorphism. -/
def HenselianComponentsStatement : Prop :=
  ∀ {R : Type u} [CommRing R] [HenselianLocalRing R] (K : Type u) [Field K] [Algebra R K]
    [IsAlgClosed K], Function.Surjective (algebraMap R K) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
      (H : GroupScheme (Spec (CommRingCat.of R))) (i : H ⟶ G), IsRelativeIdentityComponent G i →
    let S := (baseChange (Spec.algebraMap R K)).obj G
    Function.Surjective (baseChangeSectionHom (Spec.algebraMap R K) G) ∧
    Function.Bijective (rationalComponentEmbedding S) ∧ Finite (RationalComponentQuotient S) ∧
    Function.Surjective (reductionComponent K G) ∧
    (reductionComponent K G).ker = (rationalPoints.map i).range ∧
    ∀ (F : Type u) [Field F] [Algebra R F],
      ConnectedSpace ((baseChange (Spec.algebraMap R F)).obj G).X.left →
      IsIso ((baseChange (Spec.algebraMap R F)).map i)

end Langlands.GroupScheme
