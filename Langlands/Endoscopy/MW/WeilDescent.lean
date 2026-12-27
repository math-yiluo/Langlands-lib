import Langlands.Endoscopy.MW.Triplet

/-! # Finite actions of local Weil groups -/

noncomputable section

namespace Langlands.Endoscopy.MW
open Weil.Archimedean

/-- Each locally constant action with finite image comes from a finite
Galois subextension via the given projection. -/
def FiniteWeilDescent {F : Type} [Field F] {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) : Prop :=
  ∀ {A : Type} [Group A] (f : W →* A), Finite f.range → IsOpen {w | f w = 1} →
    ∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (t : Gal(K/F) →* A),
      ∀ w, t ((ρ w).restrictNormal K) = f w

/-- The three projections used for local triplets satisfy finite descent. -/
def WeilDescentStatement : Prop :=
  (∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    FiniteWeilDescent (Weil.Local.SepClosed.localProjection F (AlgebraicClosure F))) ∧
  FiniteWeilDescent realWeilProjection ∧
  FiniteWeilDescent (1 : ComplexWeil →ₜ* Gal(AlgebraicClosure ℂ/ℂ))

end Langlands.Endoscopy.MW
