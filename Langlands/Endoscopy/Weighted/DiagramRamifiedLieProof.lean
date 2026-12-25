import Langlands.Endoscopy.Weighted.DiagramRamifiedLie

/-! # Proof of the ramified transformation in the adjoint torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology
open Langlands.Ngo ClassFieldTheory.Local LocalGalois LocalGalois.Separable
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

universe a b i j k

/-- The unramified splitting field of the pinned torus model works at every
    finite Galois stage: there the integral multiplier of the covering Levi is
    nontrivial on ramified diagrams and gives the transformation and the
    cancellation criterion. -/
theorem diagramRamifiedLie : DiagramRamifiedLieStatement.{a,b,i,j,k} := by
  intro F _ _ _ _ _
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  intro K P M N ν D₀ A₀ hc hd H₀ B
  refine ⟨B.splittingField, B.splittingField_le, ?_⟩
  intro L _ _ hL
  let := LocalField.canonicalNormedField F L
  let := LocalField.canonicalNormedAlgebra F L
  let : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := F) (L := L))
  let : ProperSpace L := FiniteDimensional.proper F L
  intro H D D' A B' G T P₀ C S _ R m c U q h J X T₀ Z hf hb hr d
  -- The spectral local-field realization of the stage.
  let O := LocalField.canonicalTopologicalData F L (by
    intro x y
    rw [localNormedField_le, (ValuativeRel.valuation F).vle_iff_le])
  let I := B.integral L O hL
  let V := A₀.cover D₀ hc
  let face : V.Face := A₀.face D₀ hc hd
  have : IsAffine N.group.X.left := isAffine_of_isAffineHom N.group.X.hom
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  -- Ramification of the star action makes the barred action on inertia nontrivial.
  have hr' : J.barredInertia O ≠ 1 := by
    rw [J.barredInertia_ne_one_iff]
    obtain ⟨τ, hτ, ht⟩ := hr
    refine ⟨⟨τ.restrictNormal L, (LiePinnedModel.mem_inertia_iff_restrict L O _).mpr
      ⟨τ, hτ, rfl⟩⟩, ?_⟩
    change J.b (τ.restrictNormal L) ≠ 1
    rw [hb]
    exact ht
  refine ⟨m.coverTorusCharacter c q h J Z V.levi I,
    m.coverTorusCharacter_ne_one c q h J Z V.levi I hf hr', ?_, ?_, ?_⟩
  · intro g Y
    refine ⟨_, (m.differential_torusConjugation c q h J Z V face I g Y).symm, fun Y' he => ?_⟩
    exact ((m.ambient_conjugation_iff c q h J Z V face I g Y Y').mp he).symm
  · intro g Y Y' he
    exact m.ambient_transformation c q h J Z V face I g Y Y' he
  · intro hX W meas f z p g hg change
    exact m.ambient_row_cancels c q h J Z V face I hX W meas f z p g hg change

end Langlands.Endoscopy.Weighted
