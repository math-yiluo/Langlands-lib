import Langlands.Endoscopy.LocalDuality.EllipticTorus
import Langlands.Endoscopy.LocalDuality.ReductiveInvariant

/-! # Surjectivity via an elliptic maximal torus -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup

universe u

/-- Torsion coinvariants for an elliptic maximal torus cover those of the group. -/
def EllipticProjection : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (a : Choice F G), IsEllipticChoice F K a →
    Function.Surjective (reductiveClassesMap F K
      a.isMaximal.1.isConnectedReductive_of_fieldSplitting hG a.inclusion)

/-- Every torsion coinvariant is the invariant of a local cohomology class. -/
def ReductiveSurjectivity : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G)
    (a : ReductiveClasses F K G hG.isConnectedReductive),
    ∃ x, HasReductiveInvariant F K G hG.isConnectedReductive x a

/-- Deduce surjectivity from ellipticity by lifting torsion coinvariants and
applying naturality to the inclusion of the torus. -/
def EllipticProjectionStatement : Prop :=
  TorusFundamentalStatement.{u} → EllipticProjection.{u} ∧
  (LocalEllipticTorusStatement.{u} → TorusDualityStatement.{u} →
    ReductiveInvariant.{u} → ReductiveSurjectivity.{u})

end Langlands.Endoscopy.LocalDuality
