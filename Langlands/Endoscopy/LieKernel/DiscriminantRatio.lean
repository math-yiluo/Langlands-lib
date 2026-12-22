import Langlands.Endoscopy.LieKernel.Comparison

/-! # Discriminant ratio on corresponding regular classes -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

/-- The signed-root scales give one positive multiplier for all the absolute half
discriminants in a nonstandard correspondence. -/
def DiscriminantRatioStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K} (T : LeviTriple A B),
    letI := Fintype.ofFinite B.datum.I
    let c := ∏ i, (T.b i : F)
    let r := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F c)
    0 < r ∧ ∀ X, ToralRegular X → ∀ x ∈ stableToralClass A.pin X,
      ∀ y ∈ stableToralClass B.pin (T.lieMap X),
        lieDiscriminant F y = c * lieDiscriminant F x ∧
        0 < lieDiscriminantFactor F x ∧
        lieDiscriminantFactor F y = r * lieDiscriminantFactor F x

end Langlands.Endoscopy.LieKernel
