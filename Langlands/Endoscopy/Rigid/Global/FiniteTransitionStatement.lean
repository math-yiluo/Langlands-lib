import Langlands.Endoscopy.Rigid.Global.TateCanonical

/-! # Compatibility of distinguished classes at finite levels

Kaletha, *Global rigid inner forms*, §3.3. Combine change of exponent
with enlargement of the field and the finite set of places, after
passage to absolute Galois cohomology.
-/

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u

/-- The transition along an inclusion of admissible indices carries a
finite rigid class obtained from the arithmetic Tate components to such
a class at the smaller index. -/
def FiniteTransitionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i j : Index F) (h : i ≤ j) (hi : i.Admissible ι) (hj : j.Admissible ι)
    (x : LevelH2 ι j), x.IsDistinguished hj → (x.down h).IsDistinguished hi

end Langlands.Endoscopy.Rigid.Global
