import Langlands.Endoscopy.Weighted.DiagramCartan
import Langlands.Endoscopy.Weighted.StableToralClass
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Simply connected and central components of a toral Lie class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom A.X.hom]

/-- A point of the Lie algebra of the connected centre in toral coordinates. -/
def diagramCentralVector (d : GaloisPinningData F K G)
    (y : DiagramCenter K (pinningDatum d)) : ToralPoint (pinningDatum d) K :=
  diagramToralPoint (pinningDatum d) K
    ((centralLattice (pinningDatum d)).subtype.baseChange K y)

/-- A rational central Lie element with the prescribed geometric torus coordinates. -/
def IsDiagramCentralLie (d : GaloisPinningData F K G)
    (y : DiagramCenter K (pinningDatum d)) (Z : Additive (lieKernel G F)) : Prop :=
  Z ∈ stableToralClass d (diagramCentralVector d y) ∧
  ∀ g : Lie.AffinePoints G K, adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) Z) =
    lieKernelMapLinear G (Algebra.ofId F K) Z

/-- A derived cover in the chosen pinnings. The cocharacters are compared as
actual maps out of the multiplicative group after extension to `K`. -/
structure IsDiagramLieCover [LocallyOfFiniteType A.X.hom] [LocallyOfFiniteType G.X.hom]
    (a : GaloisPinningData F K A) (d : GaloisPinningData F K G) (f : A ⟶ G)
    (e : (pinningDatum a).Y →ₗ[ℤ] (pinningDatum d).Y)
    (j : (pinningDatum a).I ≃ (pinningDatum d).I) : Prop where
  cover : ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G) (p : A ⟶ D),
    IsSimplyConnectedDerivedCover i p ∧ f = p ≫ i
  torus : ∀ y, CommGroupScheme.groupHom y ≫ a.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map f =
    CommGroupScheme.groupHom (e y) ≫ d.toSplitPinning.inclusion
  roots : ∀ i y, d.rootDatum.root' (j i) (e y) = a.rootDatum.root' i y
  coroots : ∀ i, e (a.rootDatum.coroot i) = d.rootDatum.coroot (j i)
  star : ∀ (σ : K ≃ₐ[F] K) y,
    e ((pinningStar a σ).val.coweightEquiv.symm y) =
      (pinningStar d σ).val.coweightEquiv.symm (e y)

/-- The sum of the image of the covering torus point and the central point. -/
def diagramLiePoint (a : GaloisPinningData F K A) (d : GaloisPinningData F K G)
    (e : (pinningDatum a).Y →ₗ[ℤ] (pinningDatum d).Y)
    (x : K ⊗[ℤ] (pinningDatum a).Y) (y : DiagramCenter K (pinningDatum d)) :
    ToralPoint (pinningDatum d) K :=
  diagramToralPoint (pinningDatum d) K (e.baseChange K x) + diagramCentralVector d y

/-- The splitting on Lie algebras identifies the rational loci, even when
the regular orbit has no rational representative. -/
def DiagramLieCoverStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F K G),
    (∀ y, IsFixedToralClass d (diagramCentralVector d y) ↔ ∃! Z, IsDiagramCentralLie d y Z) ∧
    ∀ {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]
    (a : GaloisPinningData F K A) (f : A ⟶ G) e j,
    IsDiagramLieCover a d f e j → DiagramSemisimple (pinningDatum a) →
    Function.Injective (Lie.targetMapLinear f F) ∧
    Function.Bijective (Function.uncurry (diagramLiePoint a d e)) ∧
    ∀ x y,
      let X := diagramToralPoint (pinningDatum a) K x
      let U := diagramLiePoint a d e x y
      (ToralRegular U ↔ ToralRegular X) ∧
      (∀ x' y', toralOrbit Set.univ U = toralOrbit Set.univ (diagramLiePoint a d e x' y') ↔
        toralOrbit Set.univ X = toralOrbit Set.univ (diagramToralPoint (pinningDatum a) K x') ∧
        y = y') ∧
      (IsFixedToralClass d U ↔
        IsFixedToralClass a X ∧ IsFixedToralClass d (diagramCentralVector d y)) ∧
      ∀ Z, IsDiagramCentralLie d y Z →
        stableToralClass d U =
          (fun V => Lie.targetMapLinear f F V + Z) '' stableToralClass a X


end Langlands.Endoscopy.Weighted
