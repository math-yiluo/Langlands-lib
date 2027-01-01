import Langlands.Stabilization.Descent.NonstandardCoverIsogeny

/-! # Passing a scaled Cartan comparison to derived covers -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard

namespace DescentGeometry

variable {F : Type} [Field F] {G B H E : Pinned F}

/-- A signed comparison on the two downstairs root systems. It involves
no map on central cocharacters and no choice of simple-root matching. -/
structure CartanMatch (H E : Pinned F) where
  index : E.datum.I ≃ H.datum.I
  mult : E.datum.I → ℕ
  nonzero : ∀ i, 0 < mult i
  positive : ∀ i, E.datum.base.IsPos i ↔ H.datum.base.IsPos (index i)
  cartan : ∀ i j, (mult i : ℤ) * H.datum.datum.pairing (index i) (index j) =
    (mult j : ℤ) * E.datum.datum.pairing i j
  action : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) i,
    index ((E.pin.galoisAction σ).indexEquiv i) =
      (H.pin.galoisAction σ).indexEquiv (index i)
  invariant : ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) i,
    mult ((E.pin.galoisAction σ).indexEquiv i) = mult i

/-- The index and factor on a triple read through the two covering maps. -/
def CartanMatch.Induces (C : CartanMatch H E)
    (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B E) (T : Triple G B) : Prop :=
  ∀ i, X.index (T.τ i) = C.index (Y.index i) ∧ T.b i = C.mult (Y.index i)

end DescentGeometry

open DescentGeometry

/-- A positive Cartan comparison gives a triple on any two compatible
covers. Its rational cocharacter map determines the entire triple. -/
def DescentCartanCoverStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (H E : Pinned F),
    IsQuasiSplit H.group → IsQuasiSplit E.group → H.RationalChamber → E.RationalChamber →
    ∀ (G B : Pinned F) (X : DiagramDerivedCover G H) (Y : DiagramDerivedCover B E),
      CoverIsogeny.Based X → CoverIsogeny.Based Y → ∀ C : CartanMatch H E,
        ∃ T : Triple G B, C.Induces X Y T ∧
          ∀ U : Triple G B, (∀ y, U.j.push y = T.j.push y) → U = T

end Langlands.Stabilization.Descent
