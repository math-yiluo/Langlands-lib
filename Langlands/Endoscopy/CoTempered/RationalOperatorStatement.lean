import Langlands.Endoscopy.CoTempered.RationalTransport

/-! # Aubert's alternating operator under a connected rational realization -/

noncomputable section
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

/-- Pullback intertwines the operators on the entire exact finite-length
Grothendieck groups. The signed class condition for a pair can equivalently
be tested in the concrete group, using the same cuspidal series. -/
def RationalOperatorStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (D : RationalRealization F G),
    D.classMap.comp D.concreteOp.{u,v} = D.op.comp D.classMap ∧
    ∀ π σ : SmoothRep.{0,u,max (u+1) v} ℂ G, D.IsAubertDual π σ ↔
      ∃ (I : Finset D.chart.Roots) (_ : D.InSeries I π) (hπ : π.HasFiniteLength)
        (hσ : σ.HasFiniteLength),
        D.concreteOp (ofRepresentation π hπ) = (-1 : ℤ) ^ I.card • ofRepresentation σ hσ

end Langlands.Endoscopy.CoTempered
