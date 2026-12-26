import Langlands.Endoscopy.Generic.CartanDisintegration

/-! # Counting the rational orbit lifts of a Cartan cover -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows MulAction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u o

/-- A chart system lists each Cartan point of the prescribed rational orbits once,
with the weight of that orbit. The reciprocal Weyl orders give `CountsOrbits`. -/
def CartanCountsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (C : Cartans G) {Ω : Type o} [MeasurableSpace Ω] (m : Measure Ω)
    {I : Type u} (p : Ω → I) (X : OrbitalRows G I) (A : Charts P C m),
    (∀ i, 0 < weylOrder G (C.point i)) → (∀ r j, Regular G (X.point r j)) →
    (∀ᵐ w ∂m, ∀ i,
      (∀ j, w ∈ (A.chart i j).domain → ∃! k,
        ((A.chart i j).lift w).val ∈ orbit (rationalPoints G) (X.point (p w) k)) ∧
      (∀ j, w ∈ (A.chart i j).domain → ∀ k,
        ((A.chart i j).lift w).val ∈ orbit (rationalPoints G) (X.point (p w) k) →
        (A.chart i j).weight ((A.chart i j).lift w) = X.weight (p w) k) ∧
      (∀ k (z : Cartan G (C.point i)), z.val ∈ orbit (rationalPoints G) (X.point (p w) k) →
        ∃! j, w ∈ (A.chart i j).domain ∧ (A.chart i j).lift w = z)) →
    CountsOrbits P C m p X A

end Langlands.Endoscopy.Generic
