import Langlands.AbelianScheme.PolarizedEtaleDescent.EquivariantBundle
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationFibreAffine
import Langlands.AlgebraicGeometry.Picard.ProperAffineFibrewiseAmpleProof
import Langlands.AlgebraicGeometry.Picard.AmpleFiniteAffineOpen
import Langlands.GroupScheme.Descent.EquivariantAmpleEffectivity

/-! # The descended group of a polarization-preserving datum -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedEtaleDescent

open PolarizedFiniteLevel Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme.Descent

variable {P : Prerequisites.{u}} {B U : Scheme.{u}} {p : U ⟶ B} {A : AbelianScheme U}
  {W : DualWitness A} {lam : A ⟶ W.dual P}

/-- The diagonal Poincaré bundle of a polarization is ample after base change of the abelian
scheme to an affine locally noetherian scheme. -/
theorem bundle_baseChange_isAmple (hlam : W.IsPolarization P lam) {V : Scheme.{u}} [IsAffine V]
    [IsLocallyNoetherian V] (c : V ⟶ U) :
    ((LineBundle.pullback (pullback.fst A.X.hom c)).obj (bundle P W lam)).IsAmple := by
  let W' := W.pullback P c
  let lam' := W.pullbackMap P c W' lam
  have hlam' : W'.IsPolarization P lam' :=
    P.polarizationBaseChange P.preservation P.square P.universality P.stability
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.compatibility
      U V c A W.hasDual W.geometry W.inverseBundle W.evaluation
      W'.hasDual W'.geometry W'.inverseBundle W'.evaluation lam hlam
  have ham : (bundle P W' lam').IsAmple :=
    properAffineFibrewiseAmple _ _ ((baseChange c).obj A).X.hom _
      (fun s => W'.diagonalBundle_isAmple_onFibre P lam' hlam' s)
  change (poincareDiagonalBundle ((baseChange c).obj A) W'.hasDual
    (W'.parameterMap P (W.pullbackMap P c W' lam))).IsAmple at ham
  rw [DualWitness.parameterMap_pullbackMap] at ham
  exact ham.of_iso ((LineBundle.forget _).mapIso
    (poincareDiagonalBaseChangeIso P.universality c A W.hasDual (W.parameterMap P lam)))

/-- The diagonal Poincaré bundle of a polarization is ample after every base change to an
affine locally noetherian scheme. -/
theorem bundle_isBaseChangeAmple (hlam : W.IsPolarization P lam) :
    (bundle P W lam).IsBaseChangeAmple A.X.hom := by
  intro V X' _ _ c g h sq
  have h₁ := (bundle_baseChange_isAmple hlam c).pullback_of_isAffineHom sq.isoPullback.hom
  exact h₁.of_iso ((LineBundle.forget _).mapIso
    ((LineBundle.pullbackComp sq.isoPullback.hom (pullback.fst A.X.hom c)).app (bundle P W lam) ≪≫
      eqToIso (congrArg (fun m => (LineBundle.pullback m).obj (bundle P W lam))
        sq.isoPullback_hom_fst)))

/-- The group scheme over the base descended from a polarization-preserving datum along a
surjective étale map to a locally noetherian base. -/
def groupSolution [IsLocallyNoetherian B] [Etale p] [Surjective p] (D : Datum p A.toGrp)
    (hlam : W.IsPolarization P lam) (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    Solution D :=
  D.ampleSolution (equivariantBundle D hcompat) (bundle_isBaseChangeAmple hlam)

end Langlands.AbelianScheme.PolarizedEtaleDescent
