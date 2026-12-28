import Langlands.Endoscopy.Transfer.UnitLemma.OrbitalDescent
import Langlands.Endoscopy.Transfer.UnitLemma.Datum
import Langlands.Endoscopy.Weighted.JordanUnit
import Langlands.Endoscopy.Weighted.JordanCentralizer

/-! # Twisted unit descent to the logarithm in a connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer Spherical
open Weighted CharZeroLocalField
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u v

/-- The adjoint action of the image of an injective map on the Lie algebra
of its domain. -/
@[instance_reducible] def imageAdjoint {F : Type u} [Field F] {C G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom C.X.hom] (k : C ⟶ G) (hk : Function.Injective (rationalPoints.map k)) :
    MulAction (rationalPoints.map k).range (Additive (lieKernel C F)) :=
  letI := rationalAdjointAction C
  MulAction.compHom _ (MonoidHom.ofInjective hk).symm.toMonoidHom

/-- Twisted descent to the hyperspecial Lie lattice before splitting off the center.
The point is given with a topological Jordan decomposition and the action of
its integral prime-to-residue-characteristic part extends to the model. -/
def JordanDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (D : Source α) (U : SourceLevel D) (M : SourceHyperspecial U)
    (p : Regular α), WaldspurgerGroupBound F G →
    ∀ {A : Type v} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
      (i : rationalPoints G →* A) (j : rationalPoints G → A),
      TwistedRealization (rationalTwist α) i j →
      ∀ (ξ g : rationalPoints G),
      IsTwistedJordan (residueChar F) (rationalTwist α) j p.val ξ g → ξ ∈ U.K →
      (∃ e : M.model.Hom M.model (adjointAt α ξ).hom, IsIso e.hom) →
      ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (k : C ⟶ G),
      IsConnectedFixed (Aut.of (adjointAt α ξ)) k →
      ∃ hC : IsConnectedReductive C,
        letI : IsAffineHom C.X.hom := hC.isAffineHom
        let H := (rationalPoints.map k).range
        let Z := neutralPoints (D.model p).i
        WaldspurgerGroupBound F C ∧
        ∃ (N : IntegralModel ↥𝒪[F] F C) (e : N.Hom M.model k),
          IsReductive N.group ∧ IsClosedSubgroup e.hom ∧
          N.integralPoints = U.K.toSubgroup.comap (rationalPoints.map k) ∧
          ∃ (X : Additive (lieKernel C F)), IsSubgroupLog k g X ∧
          (∀ Y, IsSubgroupLog k g Y → Y = X) ∧
          (X ∈ hyperspecialLattice N ↔ g ∈ U.K) ∧
          ∃ (hi : Function.Injective (rationalPoints.map k)) (hZH : Z ≤ H),
            letI := imageAdjoint k hi
            ∃ hX : Z.subgroupOf H ≤ MulAction.stabilizer H X,
              ∀ (hω : Z ≤ D.ω.ker) (n : OrbitMeasure D.dg H)
                (l : OrbitMeasure n.dh (Z.subgroupOf H)),
                n.dh.real {h : H | h.val ∈ U.K} = 1 →
                Measure.map (Subgroup.subgroupOfEquivOfLe hZH) l.dh = (D.neutral p).dh →
                let f := lieUnitOrbit Z H D.ω hω X (hyperspecialLattice N) hX
                Integrable f l.ν ∧
                orbital (rationalTwist α) p.val (D.le p) (D.neutral p) D.ω (U.test 1) =
                  ∫ q, f q ∂l.ν

end Langlands.Endoscopy.Transfer.UnitLemma
