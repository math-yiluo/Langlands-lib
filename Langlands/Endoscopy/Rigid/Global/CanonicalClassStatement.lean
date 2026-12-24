import Langlands.Endoscopy.Rigid.Global.CanonicalClass

/-! # Characterization of the canonical global rigid class

Kaletha, *Global rigid inner forms*, Proposition 3.5.2, with the finite
condition imposed at all admissible indices.
-/

namespace Langlands.Endoscopy.Rigid.Global

open Galois

universe u

/-- For each admissible exhaustive tower there is a unique global class with
the distinguished finite images and the prescribed adelic image. -/
def CanonicalClassStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Tower F), S.Admissible ι → ∃! ξ : BandH2 ι, ξ.IsCanonical S

end Langlands.Endoscopy.Rigid.Global
