import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # Splitting rational idempotents of virtual twists -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A rational idempotent commuting with virtual Frobenius splits by maps
intertwining virtual Frobenius at the same place and period. -/
def VirtualIdempotentStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) (x : End0 X.abelian) : Prop :=
  IsIdempotentElem x → Commute X.frobenius x →
  ∃ (Y : VirtualTwist v r) (q : Rationalization.of X.abelian ⟶ Rationalization.of Y.abelian)
      (j : Rationalization.of Y.abelian ⟶ Rationalization.of X.abelian),
    q ≫ j = x.asHom ∧ j ≫ q = 𝟙 _ ∧
    j ≫ X.frobenius.asHom = Y.frobenius.asHom ≫ j ∧
    X.frobenius.asHom ≫ q = q ≫ Y.frobenius.asHom

end Langlands.Shimura.PEL.KottwitzPointCount
