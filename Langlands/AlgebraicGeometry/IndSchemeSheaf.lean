import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.AlgebraicGeometry.AffineFpqc

/-! # Descent for sequential ind-schemes on affine tests -/

universe u v

open CategoryTheory

namespace Langlands

/-- A functor presented as an increasing union of scheme stages is an fpqc sheaf. -/
def IndSchemeSheafStatement : Prop :=
  ∀ {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v},
    IndSchemePresentation F →
      Presieve.IsSheaf (AffineFpqc.topology k) (AffineFpqc.presheaf F)

end Langlands
