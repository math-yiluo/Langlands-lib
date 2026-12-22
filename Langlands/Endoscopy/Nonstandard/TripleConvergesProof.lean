import Langlands.Endoscopy.Nonstandard.TripleSumTransfer
import Langlands.Endoscopy.Weighted.RegularToralOrbitClosedProof
import Langlands.Endoscopy.Weighted.CoverIntegrability
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Convergence of orbital integrals over regular stable toral classes -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

attribute [local instance] lieTopology pointTopology pointMeasurable pointBorel lieMeasurable
  quotientMeasurable quotientBorel pointTopGroup

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Every rational point of the stable toral class of a regular toral point is
geometrically regular toral: the class membership supplies the conjugator and
the torus vector, whose root values are the nonzero values of the point. -/
theorem stableToralClass_isRegularToral {A : DiagramPinned F K} (X : ToralPoint A.datum K)
    (hX : ToralRegular X) (Y : A.lie) (hY : Y ∈ stableToralClass A.pin X) :
    RationalLie.IsRegularToral A.group Y := by
  obtain ⟨t, ht, g, hg⟩ := hY
  refine ⟨K, inferInstance, inferInstance, A.pin.toSplitPinning, t, fun i => ?_, g, hg⟩
  rw [ht]
  exact hX i

/-- Orbital integrals of tests over the rational orbits of a regular stable
toral class converge: these orbits are closed. -/
theorem stableFamilyConverges : StableFamilyConvergesStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A dg X hX D f i
  have hRed : IsConnectedReductive A.group :=
    IsConnectedReductive.of_fieldExtension A.pin.isConnectedReductive
  have : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
  have hreg := stableToralClass_isRegularToral X hX (D.point i) (D.reps.mem i)
  have hc : IsClosed (orbit (rationalPoints A.group) (D.point i)) :=
    RationalLie.regularToralOrbitClosed A.group hRed (D.point i) hreg
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F A.lie := ⟨rfl⟩
  have : ContinuousAdd A.lie := IsModuleTopology.toContinuousAdd F _
  let c := Lie.coordinateEquiv (Lie.finiteCoordinates A.group) F
  let e : A.lie ≃ₜ (Fin _ → F) :=
    { c.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap c.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap }
  have : T2Space A.lie := e.isEmbedding.t2Space
  have : LocallyCompactSpace A.lie := e.isOpenEmbedding.locallyCompactSpace
  have : ContinuousSMul (rationalPoints A.group) A.lie := RationalLie.adjoint_continuous A.group
  have : LocallyCompactSpace (rationalPoints A.group) := rationalPoint_locallyCompactSpace F A.group
  have : SecondCountableTopology (rationalPoints A.group) :=
    rationalPoint_secondCountableTopology F A.group
  have he := RationalLie.closedOrbitEmbedding _ (D.point i) hc
  have hcomp : ActionOrbital.orbitFunction (rationalPoints A.group) (D.point i) f.val =
      f.val ∘ ActionOrbital.orbitFunction (rationalPoints A.group) (D.point i) id := by
    funext q
    induction q using Quotient.inductionOn with | h g => rfl
  have := (D.measures i).right
  have := (D.measures i).quotient.regular
  change Integrable (ActionOrbital.orbitFunction (rationalPoints A.group) (D.point i) f.val)
    (D.measures i).dq
  rw [hcomp]
  exact (f.prop.1.continuous.comp he.continuous).integrable_of_hasCompactSupport
    (f.prop.2.comp_isClosedEmbedding he)

end Langlands.Endoscopy.Nonstandard
