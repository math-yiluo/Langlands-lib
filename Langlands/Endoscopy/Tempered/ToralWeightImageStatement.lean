import Langlands.GroupScheme.Rational.TangentImageBaseChange
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerStatement

/-! # Identifying the zero weight with the actual torus differential -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie
open scoped _root_.CategoryTheory.MonObj TensorProduct

universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- The zero weight over the extension is the image of the geometric torus
and the scalar extension of the original toral image. Rational membership
can therefore be tested after extending scalars. -/
def ToralWeightImageStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    (i : T.toGrp ⟶ G),
    let b := algebraBaseMap F K
    let GK := (GroupScheme.baseChange b).obj G
    let TK := (CommGroupScheme.baseChange b).obj T
    let j := (GroupScheme.baseChange b).map i
    letI : IsAffineHom GK.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
    letI : IsAffineHom TK.toGrp.X.hom :=
      inferInstanceAs (IsAffineHom (Limits.pullback.snd T.toGrp.X.hom b))
    IsConnectedReductive GK → IsMaximalTorus (T := TK) (G := GK) j →
      let A := weightSpace (T := TK) (G := GK) j 0
      let S := LinearMap.range (targetMapLinear i F)
      A = LinearMap.range (targetMapLinear (G := TK.toGrp) (H := GK) j K) ∧
        A = RelativeRoot.extendedLieSubmodule (K := K) G S ∧
        ∀ x, schemeScalarExtension (K := K) G (1 ⊗ₜ[F] x) ∈ A ↔ x ∈ S

end Langlands.Endoscopy.Tempered
