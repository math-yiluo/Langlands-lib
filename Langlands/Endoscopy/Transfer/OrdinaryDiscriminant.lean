import Langlands.Endoscopy.Transfer.Matching
import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.GroupScheme.GaloisPointRational

/-! # The ordinary discriminant in root and orbital integral conventions -/

noncomputable section
open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Ordinary

open Langlands.GroupScheme GaloisPointComparison SimultaneousTransfer

universe u

/-- A regular torus representative after passing to a splitting field. The isomorphism
may include both change of form and conjugation over that field. -/
structure Presentation {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
    {G G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₀.X.hom] (p : rationalPoints G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G₀)
    (t : Lie.AffinePoints T.toGrp F) : Prop where
  source : IsConnectedReductive G
  target : IsConnectedReductive G₀
  maximal : IsMaximalTorus i
  split : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp
  regular : ∀ a ∈ TransferFactor.rootFinset K i,
    TransferFactor.rootValue (TransferFactor.pointValues F K T t) a ≠ 1
  represents : ∃ e : baseChanged F K G ≅ baseChanged F K G₀,
    toUnit _ ≫ rationalPoints.map e.hom (rationalExtend F K G p) =
      rationalBaseChangePoint F K T t ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom

/-- Compare the determinant on the moving quotient with the root product, and
identify the coefficient used in ordinary matching with the toral factor IV. -/
def OrdinaryDiscriminantStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K],
  (∀ {G G₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom G₀.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : rationalPoints G) (_hp : TwistedSemisimple (Iso.refl G) p)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G₀)
    (t : Lie.AffinePoints T.toGrp F), Presentation K p i t →
    algebraMap F K (movingDet (adjointDifferential (Iso.refl G) p)) =
      ∏ a ∈ TransferFactor.rootFinset K i,
        (1 - TransferFactor.rootValue (TransferFactor.pointValues F K T t) a) ∧
    ∀ v : AbsoluteValue F ℝ,
      Real.sqrt (v (movingDet (adjointDifferential (Iso.refl G) p))) =
        TransferFactor.weylDiscriminant v (TransferFactor.rootFinset K i)
          (TransferFactor.pointValues F K T t)) ∧
  (∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G G₀ H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {φ : J ≅ J} (E : Auxiliary (Iso.refl H) φ) (δ : Regular φ) (p : Regular (Iso.refl G))
    {T TH : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G₀) (j : TH.toGrp ⟶ H) (f : TH ⟶ T) (γH : Lie.AffinePoints TH.toGrp F),
    Presentation K p.val i (TransferFactor.pointImage f γH) →
    Presentation K (E.project δ.val) j γH →
    deltaIV (Iso.refl G) E δ p =
      (TransferFactor.deltaIVOf K (LocalField.residueNormalizedAbsoluteValue F) i j f γH : ℂ))

end Langlands.Endoscopy.Transfer.Ordinary
