import Langlands.Endoscopy.Rigid.Global.CocharacterSum

/-! # The image of localization on rigid cocharacters

Exactness in the middle of the bottom row of Kaletha, *Global rigid inner
forms*, Corollary 3.7.4, in the absolute orbit model.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u t

/-- The one obstruction to globalizing a finitely supported family of local
cocharacter classes is its sum modulo the full augmentation of the inner group. -/
def CocharacterExactStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (Y : Type t) [AddCommGroup Y] (coeff : CocharacterData Gal(AlgebraicClosure F/F) Y)
    (i : Index F), i.Splits coeff → ∀ x : (absoluteSystem ι).LocalFamily coeff,
      (absoluteSystem ι).sumMap coeff x = 0 ↔
        ∃ y : GlobalPlusTor ι coeff, (absoluteSystem ι).localizations coeff y = x

end Langlands.Endoscopy.Rigid.Global
