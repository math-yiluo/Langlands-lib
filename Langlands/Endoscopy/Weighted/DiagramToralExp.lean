import Langlands.Endoscopy.Weighted.DiagramGeometricExp
import Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferential
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

/-! # Restriction of the geometric exponential graph to a maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

/-- Evaluate the characters of the base changed torus on a geometric point. -/
def diagramGeometricValue {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : affinePoints T.toGrp (CommAlgCat.of F K)) :
    characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) →+ Additive Kˣ :=
  LocalExp.pointValue (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (rationalCoeffEquiv K (baseChanged F K T.toGrp) ((baseChangeCoeffEquiv F K T.toGrp).symm t))

/-- The exponential of a geometric toral vector is a point of the same
torus. The graph pulls back to that torus and gives a single scalar
exponential on all character differentials. -/
def DiagramToralExpStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ G), IsConnectedReductive G → IsMaximalTorus i →
    let K := SeparableClosure F
    letI : TopologicalSpace K := LocalGalois.Separable.sepClosureTopology F
    let A := CommAlgCat.of F K
    ∀ (X : Additive (lieKernel T.toGrp K)) (g : G.affinePoints A),
    DiagramExpPair G (Lie.targetMapLinear i K X) g →
      ∃ t, affinePointsTarget T.toGrp i A t = g ∧ DiagramExpPair T.toGrp X t ∧
        ∃ f : K → K, f 0 = 1 ∧ ∀ χ,
          let z := diagramGeometricDifferential K T χ X
          HasSum (fun m : ℕ => z ^ m / (m.factorial : K)) (f z) ∧
          ((diagramGeometricValue K T t χ).toMul : K) = f z


end Langlands.Endoscopy.Weighted
