import Langlands.AbelianScheme.RegularModel.PicardTorsionSpecializationStatement
import Langlands.AbelianScheme.RegularModel.ProperLocalPicardTorsion

/-! # Prime-to-residue-characteristic Picard torsion specializes injectively -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Restriction to the reduced closed fibre is injective on the indicated Picard torsion
of a regular proper model. -/
theorem regularModelPicardTorsionSpecialization :
    RegularModelPicardTorsionSpecializationStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c f i _ hmodel h hh
  have : IsProper f := hmodel.2.1
  intro L hL M hM he
  apply eq_of_div_eq_one
  apply RegularModel.pic_eq_one_of_reducedClosedFibre f hh
  · change L ^ h = 1 at hL
    change M ^ h = 1 at hM
    rw [div_pow, hL, hM, div_one]
  · change Scheme.Pic.mapHom ((modelClosedFibre f).nilradical.subschemeι ≫ modelClosedFibreι f)
      (L / M) = 1
    rw [map_div, he, div_self']

end Langlands.AbelianScheme
