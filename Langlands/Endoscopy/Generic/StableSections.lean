import Langlands.Endoscopy.Generic.StableParameters

/-! # Open representatives for all regular stable Lie classes -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The parameter space is open in the disjoint union of the rational Cartans.
Its projection embeds openly in the quotient by stable conjugacy. -/
def StableSectionsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (K : Type u) [Field K] [Algebra F K] [IsAlgClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (E : Cartans G), P.IsKernel →
    ∃ U : Set (Σ i, Cartan G (E.point i)), IsOpen U ∧
      (∀ z ∈ U, Regular G z.2.val) ∧
      (∀ x, Regular G x → ∃! z : U, z.val.2.val ∈ LieKernel.stable G K x) ∧
      IsOpenEmbedding (fun z : U => stableProjection K G z.val.2.val)

end Langlands.Endoscopy.Generic
