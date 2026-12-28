import Langlands.Endoscopy.LieKernel.Analysis

/-! # Rational conjugacy on a pair of Cartans -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory MulAction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- Rational conjugacy between regular points of fixed Cartans is given by at most
the rational Weyl order many linear isomorphisms, each induced by a single
rational conjugation and preserving the self-dual measures. -/
def RationalGraphsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ), P.IsKernel →
    ∀ {x y : Space G}, Regular G x → Regular G y →
    ∃ (n : ℕ) (e : Fin n → Cartan G x ≃ₗ[F] Cartan G y),
      n ≤ weylOrder G y ∧ Function.Injective e ∧
      (∀ i, MeasurePreserving (e i) (P.dZ x) (P.dZ y) ∧
        ∃ g : rationalPoints G, ∀ v, (e i v).val = g • v.val) ∧
      ∀ (v : Cartan G x) (w : Cartan G y), Regular G v.val → Regular G w.val →
        (w.val ∈ orbit (rationalPoints G) v.val ↔ ∃! i, e i v = w)

end Langlands.Endoscopy.Generic
