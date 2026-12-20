import Langlands.Endoscopy.Weighted.TwistedLeviModel
import Langlands.Endoscopy.TwistedSpaceExamples
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # The hyperspecial condition on the twisted space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Conventions

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology Endoscopy Endoscopy.Weighted

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance unramifiedAffine : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

local instance groupAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

local instance pointTopology : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- Quasi-split over the ground field and split over its maximal unramified extension. -/
def groupUnramified (G : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  IsQuasiSplit G ∧ ∃ (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    (i : T.toGrp ⟶ baseChanged F (inertiaFixedField F) G),
      IsSplitTorus T.toGrp ∧ IsMaximalTorus i

/-- Integral compatibility of the pinning with the model. The split torus extends
as a closed split torus and the simple vectors generate their integral root lines. -/
def integralPinning (M : LocalFieldIntegralModel F G)
    (D : GaloisCompatiblePinningData F (inertiaFixedField F) G) : Prop :=
  let N := M.baseChangeUnramified
  let p := D.pinning
  (∃ (T : CommGroupScheme (Spec (CommRingCat.of (fixedFieldIntegers F))))
    (i : T.toGrp ⟶ N.group)
    (e : p.torus ≅ (CommGroupScheme.baseChange
      (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).obj T),
    IsSplitTorus T.toGrp ∧ IsClosedSubgroup i ∧
    p.inclusion = CommGroupScheme.groupHom e.hom ≫ N.genericTorusMap T i) ∧
  ∀ (a : p.base.support) (c : inertiaFixedField F),
    (GenericLie.equiv (fixedFieldIntegers F) _).symm (c • p.pinning.rootVector a) ∈
      N.lieLattice ↔ c ∈ Set.range (algebraMap (fixedFieldIntegers F) (inertiaFixedField F))

/-- A hyperspecial model from an `F`-pinning. -/
structure PinnedLevel (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] where
  model : LocalFieldIntegralModel F G
  reductive : IsReductive model.group
  data : GaloisCompatiblePinningData F (inertiaFixedField F) G
  compatible : integralPinning model data

/-- After left multiplication by an integral element over the maximal
unramified extension, the given action preserves the pinning. -/
def PinnedLevel.correctable (A : PinnedLevel G) (β : G ≅ G) : Prop :=
  ∃ (t : rationalPoints (baseChanged F (inertiaFixedField F) G))
    (e : A.data.pinning.Iso A.data.pinning),
    t ∈ A.model.baseChangeUnramified.integralPoints ∧
    e.groupIso = (GroupScheme.baseChange (baseMap F (inertiaFixedField F))).mapIso β ≪≫
      innerIso _ t

/-- In the rational chart `x ↦ xδ`, a hyperspecial coset is a two-sided
unit whose chosen point has action `Int(x) ∘ ad(δ)` admitting the correction. -/
def mwHyperspecial (δ : G ≅ G) : Prop :=
  ∃ (A : PinnedLevel G) (U : TwistedUnit (TwistedSpace.ofAut (rationalPoints.mapEquiv δ))),
    U.K = A.model.integralPoints ∧ A.correctable (δ ≪≫ G.innerIso U.origin)

/-- A pinned level preserved by the twisting action gives the required coset.
In the ordinary specialization the coset requirement is exactly existence of a
pinned level. Such a level already gives the splitting over the unramified field. -/
def HyperspecialStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom],
    (∀ (δ : G ≅ G) (A : PinnedLevel G),
      (rationalPoints.mapEquiv δ) '' (A.model.integralPoints : Set (rationalPoints G)) =
        (A.model.integralPoints : Set (rationalPoints G)) →
      A.correctable δ → mwHyperspecial δ) ∧
    (TwistedSpace.ofAut (rationalPoints.mapEquiv (Iso.refl G)) =
      TwistedSpace.ordinary (rationalPoints G)) ∧
    (mwHyperspecial (Iso.refl G) ↔ Nonempty (PinnedLevel G)) ∧
    (∀ (δ : G ≅ G), mwHyperspecial δ → IsQuasiSplit G → groupUnramified G)

end Langlands.Stabilization.Conventions
