import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The Lie algebra of a Levi in an ambient simply connected cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p n : DiagramPinned F K}

/-- The map from the preimage of a split-torus centralizer in the
simply connected cover of the ambient derived group. -/
def IsAmbientLeviCover (f : p.group ⟶ n.group) : Prop :=
  ∃ (G D C : GroupScheme (Spec (CommRingCat.of F))) (d : D ⟶ G) (π : C ⟶ D)
    (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ G)
    (i : n.group ⟶ G) (j : p.group ⟶ C),
    IsSimplyConnectedDerivedCover d π ∧ IsSplitSubtorus a ∧
    (torusCentralizer a).IsRepresentedBy i ∧ IsClosedSubgroup j ∧
    j ≫ π ≫ d = f ≫ i ∧
    SubgroupFunctor.range j = (SubgroupFunctor.range i).comap (π ≫ d)

/-- Compatibility of the map of cocharacters with the actual Levi map. -/
def IsLeviTorusMap (f : p.group ⟶ n.group) (e : p.datum.Y →ₗ[ℤ] n.datum.Y) : Prop :=
  ∀ y, CommGroupScheme.groupHom y ≫ p.pin.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map f =
    CommGroupScheme.groupHom (e y) ≫ n.pin.toSplitPinning.inclusion

/-- The action on the covering Lie algebra is determined by its differential
image. The acting group is the entire Levi over the indicated field. -/
def HasLeviLieAction (f : p.group ⟶ n.group) (E : Type) [Field E] [Algebra F E] : Prop :=
  Function.Injective (Lie.targetMapLinear f E) ∧
  ∃! ρ : Lie.AffinePoints n.group E →* Module.End E (Additive (lieKernel p.group E)),
    ∀ r X, Lie.targetMapLinear f E (ρ r X) = adjoint n.group E r (Lie.targetMapLinear f E X)

/-- Conjugation and rational loci for a Levi preimage, with a central shift. -/
def DiagramLeviCoverStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {p n : DiagramPinned F K} (f : p.group ⟶ n.group),
    IsAmbientLeviCover (p := p) (n := n) f →
    HasLeviLieAction (p := p) (n := n) f F ∧ HasLeviLieAction (p := p) (n := n) f K ∧
    ∀ e, IsLeviTorusMap (p := p) (n := n) f e →
    ∀ x y Z, IsDiagramCentralLie n.pin y Z →
      stableToralClass n.pin (diagramLiePoint p.pin n.pin e x y) =
        (fun X => Lie.targetMapLinear f F X + Z) ''
          stableToralClass p.pin (diagramToralPoint p.datum K x)

end Langlands.Endoscopy.Weighted
