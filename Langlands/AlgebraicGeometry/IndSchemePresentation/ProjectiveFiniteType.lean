import Langlands.AlgebraicGeometry.IndSchemePresentation
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! # Projective presentations are of finite type -/

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.IndSchemePresentation

/-- Each projective stage is proper over the base, hence locally of finite type
and quasi-compact. -/
theorem Projective.finiteType {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}
    {P : IndSchemePresentation F} (h : P.Projective) : P.FiniteType := by
  intro n
  have hp := (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mp (h n)).2
  exact ⟨inferInstance, inferInstance⟩

end Langlands.IndSchemePresentation
