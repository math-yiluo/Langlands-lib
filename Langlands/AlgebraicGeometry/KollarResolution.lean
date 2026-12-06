import Langlands.AlgebraicGeometry.BlowupSequence
import Langlands.AlgebraicGeometry.NormalCrossingsDensity
import Langlands.AlgebraicGeometry.ResolutionGeometry
import Langlands.AlgebraicGeometry.ResolutionOfSingularities

/-! # Resolution by a blow-up sequence -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- The sequence and conclusions of Kollár's Theorem 36(1)–(3) over `ℂ`,
with the boundary condition expressed by its open complement. -/
def KollarResolutionStatement : Prop :=
  ∀ (P : Over (Spec (.of ℂ))) [LocallyOfFiniteType P.hom] [QuasiCompact P.hom],
    ∃ (Y : Scheme) (seq : BlowupSequence P.left Y),
      Smooth (seq.hom ≫ P.hom) ∧ IsIso (seq.hom ∣_ P.hom.smoothLocus) ∧
        let R := Over.mk (seq.hom ≫ P.hom)
        let V := seq.hom ⁻¹ᵁ P.hom.smoothLocus
        IsStrictNormalCrossingsComplement (Over.homMk V.ι rfl : Over.mk (V.ι ≫ R.hom) ⟶ R)

/-- The blow-up sequence resolution implies the resolution statement for all smooth opens. -/
theorem resolutionOfSingularities_of_kollar (h : KollarResolutionStatement) :
    ResolutionOfSingularitiesStatement := by
  intro P _ _
  obtain ⟨Y, seq, hSmooth, hIso, hSNC⟩ := h P
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  let R := Over.mk (seq.hom ≫ P.hom)
  let V := seq.hom ⁻¹ᵁ P.hom.smoothLocus
  have hDense : Dense (V : Set Y) := by
    have hRange := hSNC.dense_range
    change Dense (Set.range V.ι) at hRange
    rwa [Scheme.Opens.range_ι] at hRange
  refine ⟨R, hSmooth, Over.homMk seq.hom rfl, seq.isProper, ?_⟩
  intro U hU
  exact resolutionClauses_of_smoothLocus P.hom seq.hom hDense U

end Langlands.AlgebraicGeometry
