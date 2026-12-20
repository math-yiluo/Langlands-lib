import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Langlands.GroupScheme.Rational.SubquotientSpectralIntegrality
import Langlands.GroupScheme.Torus.Maximal

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped GroupScheme.Lie.FieldLie

universe u

attribute [local instance] actualDescentPointTop actualDescentLieTop actualDescentLieContinuousAdd

set_option maxRecDepth 4096 in
/-- The algebraic adjoint representation acts continuously for the rational
point topology and the module topology on the Lie algebra. -/
theorem adjoint_continuous {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    ContinuousSMul (rationalPoints G) (Space G) := by
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c F
  let ρ := Lie.adjointRepresentation c
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have h := ρ.rationalMatrixContinuousMap.continuous
  have h₁ := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have h₂ := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  constructor
  apply (h₂.comp ((h.comp continuous_fst).matrix_mulVec (h₁.comp continuous_snd))).congr
  rintro ⟨g,x⟩
  change e.symm ((ρ.rationalMatrix g : Matrix (Fin _) (Fin _) F) *ᵥ e x) = g • x
  apply e.symm_apply_eq.mpr
  rw [MatrixRepresentation.rationalMatrix_eq_affineMatrix]
  exact Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
    (AffineWeil.sectionsCoeffEquiv F G g) x

/-- Closedness in the module topology of a regular toral rational adjoint orbit. -/
def ToralOrbitClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G →
    ∀ (x : Space G), lieDiscriminant F x ≠ 0 →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (t : S.toGrp ⟶ G),
      IsMaximalTorus t → (Lie.elementCentralizer G x.toMul).IsRepresentedBy t →
      IsClosed (orbit (rationalPoints G) x)

end Langlands.Endoscopy.Weighted.RationalLie
