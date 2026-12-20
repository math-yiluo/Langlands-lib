import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.Endoscopy.CoTempered.FirstWitnessInputs
import Langlands.Representation.Exponents.ArbitraryParabolicTempered

/-! # Casselman's criterion for the supercuspidal factors of a classical Jacquet module -/

namespace Langlands.Endoscopy.CoTempered

open Aubert.General.RepresentedParabolic

universe u v

/-- Rational temperedness implies the nonnegative twist condition in the first witness
for each realized classical parabolic system, with the same topology on the block field. -/
def RationalCasselmanStatement : Prop :=
  ∀ (F E G : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [tE : TopologicalSpace E] [Algebra F E]
    [FiniteDimensional F E] [IsModuleTopology F E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : ClassicalParabolics E G) (D : C.RationalRealization F) (T : LocalFieldData E),
    T.topology = tE → ∀ σ : SmoothRep.{0,u,v} ℂ G,
    letI : T2Space F := BruhatTits.localField_t2Space F
    IsNormalizedExponentTempered D.chart.reductive (D.rep σ) → C.CasselmanNonnegative T σ

end Langlands.Endoscopy.CoTempered
