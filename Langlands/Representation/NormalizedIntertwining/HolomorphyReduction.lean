import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.PairFactorExistence
import Langlands.Representation.NormalizedIntertwining.UnitaryIsomorphism
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphy
import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphy

/-!
# Reduction of Mœglin–Waldspurger §I.1 (2) and (3) to the rank-one and convergent cases

Two implications. The cocycle relation, the existence of presentations of the unnormalized
operators and of the pair factors, and holomorphy for adjacent transpositions on the unitary
axis imply MW §I.1 (3). With in addition the convergent tempered case they imply MW §I.1 (2).
See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- MW §I.1 (3) follows from the cocycle relation, the existence of unnormalized
presentations and of the pair factors, and the case of adjacent transpositions. -/
def UnitaryIsomorphismReductionStatement : Prop :=
  NormalizedCocycleStatement.{uF, uV} →
  UnnormalizedPresentationExistence.{uF, uV} →
  InversionPairFactorsExistence.{uF, uV} →
  AdjacentUnitaryHolomorphyStatement.{uF, uV} →
    UnitaryIsomorphismStatement.{uF, uV}

/-- MW §I.1 (2) follows from the cocycle relation, the existence of unnormalized
presentations and of the pair factors, the case of adjacent transpositions on the unitary
axis and the convergent tempered case. -/
def TemperedHolomorphyReductionStatement : Prop :=
  NormalizedCocycleStatement.{uF, uV} →
  UnnormalizedPresentationExistence.{uF, uV} →
  InversionPairFactorsExistence.{uF, uV} →
  AdjacentUnitaryHolomorphyStatement.{uF, uV} →
  TemperedStrictHolomorphyStatement.{uF, uV} →
    TemperedHolomorphyStatement.{uF, uV}

end Langlands.NormalizedIntertwining
