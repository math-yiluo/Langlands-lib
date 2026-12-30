import Langlands.Endoscopy.LieKernel.Analysis

/-! # A discriminant bound on conjugation of a Cartan -/

namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u

/-- Controlling the conjugate of one regular point controls conjugation on
compact subsets of its Cartan after multiplication by the discriminant. -/
def CartanConjugatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    Pairing G → ∀ x : Space G, Regular G x →
    ∀ C : Set (Cartan G x), IsCompact C →
    ∀ K : Set (Space G), IsCompact K →
    ∃ B : Set (Space G), IsCompact B ∧
      ∀ z : Cartan G x, Regular G z.val → ∀ p : rationalPoints G, p⁻¹ • z.val ∈ K →
        ∀ v ∈ C, lieDiscriminant F z.val • (p⁻¹ • v.val) ∈ B

end Langlands.Endoscopy.LieTrace
