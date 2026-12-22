import Langlands.Endoscopy.Weighted.DiagramToralExp
import Langlands.Endoscopy.Weighted.ToralConjugation

/-! # Exponential transport through the inverse diagram differential -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology
open scoped GeometricLie

/-- Transport a rational topologically unipotent element of `R` to
`T` geometrically. Lift its logarithm through `dq` and realize it
exponentially on `W` using the prime-to-`p` denominator of an inverse. -/
def DiagramIsogenyExpStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {R T W : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom R.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom] [IsAffineHom W.toGrp.X.hom]
    (j : R.toGrp ⟶ G) (i : T.toGrp ⟶ G) (q : W.toGrp ⟶ T.toGrp)
    (r : T.toGrp ⟶ W.toGrp) (n : ℕ),
    IsConnectedReductive G → IsMaximalTorus j → IsMaximalTorus i → IsTorus W.toGrp →
    0 < n → (residueChar F).Coprime n → r ≫ q = CommGroupScheme.groupHom (n • 𝟙 T) →
    WaldspurgerGroupBound F R.toGrp →
    let K := SeparableClosure F
    let A := CommAlgCat.of F K
    letI : IsAffine R.toGrp.X.left := isAffine_of_isAffineHom R.toGrp.X.hom
    letI : TopologicalSpace (rationalPoints R.toGrp) := rationalPointTopology F R.toGrp.X
    (∃ h c, GeometricLie.ConjugatesTori K j i h c) ∧
    ∀ u : rationalPoints R.toGrp, IsTopUnipotent (residueChar F) u →
    ∃ Y : Additive (lieKernel R.toGrp F), IsTopNilpotent R.toGrp Y ∧
      IsLieExponential R.toGrp Y u ∧
      let Y₀ := Lie.targetMapLinear j F Y
      let u₀ := rationalPoints.map j u
      IsTopNilpotent G Y₀ ∧ IsLieExponential G Y₀ u₀ ∧
      ∀ h c, GeometricLie.ConjugatesTori K j i h c →
      ∃ (X : Additive (lieKernel T.toGrp K)) (t : affinePoints T.toGrp A),
        h • (GeometricLie.extend K G Y₀).val = Lie.targetMapLinear i K X ∧
        MulAut.conj h (twistRationalMap F G u₀) = affinePointsTarget T.toGrp i A t ∧
        DiagramExpPair T.toGrp X t ∧
        (∃ f : K → K, f 0 = 1 ∧ ∀ χ, ((diagramGeometricValue K T t χ).toMul : K) =
          f (diagramGeometricDifferential K T χ X)) ∧
        ∃ (Z : Additive (lieKernel W.toGrp K)) (a : affinePoints W.toGrp A),
          Lie.targetMapLinear q K Z = X ∧ (n : K) • Z = Lie.targetMapLinear r K X ∧
          affinePointsTarget W.toGrp q A a = t ∧ DiagramExpPair W.toGrp Z a


end Langlands.Endoscopy.Weighted
