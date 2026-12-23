import Langlands.Endoscopy.LieKernel.Analysis

/-! # The two orientations of a nonstandard kernel comparison -/

namespace Langlands.Endoscopy.LieGlobal

open Weighted Nonstandard LieKernel HarmonicAnalysis

/-- Reverse all geometric and analytic data, leaving the original kernels
and their measure choices fixed. -/
def Reverses {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K}
    (T : LeviTriple A B) (U : LeviTriple B A) : Prop :=
  U.j.pull = T.j.pull.symm ∧ U.j.push = T.j.push.symm ∧
    U.τ = T.τ.symm ∧ (∀ i, U.b i = (T.b (T.τ.symm i))⁻¹) ∧
    U.lieMap = T.lieMap.symm ∧
    (∀ x y, T.Corresponds x y ↔ U.Corresponds y x) ∧
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel A.group ψ) (Q : Kernel B.group ψ),
      (NonstandardCompatible T P Q ↔ NonstandardCompatible U Q P) ∧
      (NonstandardComparison T P Q ↔ NonstandardComparison U Q P)

/-- Inverting the rational isogeny and the root bijection gives a triple whose
Lie map, regular correspondence, kernel compatibility and kernel identity are
the reversals of the original ones. The measures in the two kernels are fixed. -/
def NonstandardReversalStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] {A B : DiagramPinned F K},
    (∀ T : LeviTriple A B, ∃ U : LeviTriple B A, Reverses T U) ∧
    (∀ T : Triple A B, ∃ U : Triple B A, Reverses T.toLeviTriple U.toLeviTriple)

end Langlands.Endoscopy.LieGlobal
