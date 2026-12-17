import Langlands.AlgebraicGeometry.NormalizationModuli.CurveFlat
import Langlands.AlgebraicGeometry.NormalizationModuli.FullFibreOpen
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization.Reduced

/-! # Fine moduli of simultaneous normalizations of covers of curves -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

open Scheme.IdealSheafData SchemeFiberGeometry NormalizationModuli
open Langlands.GroupScheme.IdentityJet

namespace NormalizationModuli

variable {A X Y : Scheme.{u}} {q : Y ⟶ X} {x : X ⟶ A} {I : X.IdealSheafData}

/-- The discriminant pulled back to the cover bounds all simultaneous normalizations,
including those over nonreduced test schemes. -/
theorem IsDiscriminantDivisor.admitsBound [AlgebraicGeometry.IsNoetherian A]
    (hI : IsDiscriminantDivisor q x I) (h : IsGenericallyEtaleCurveCover q x) :
    AdmitsBound (q ≫ x) (I.comap q) := by
  have : Smooth x := h.2.1
  have := ((nonemptyGeometricallyConnectedPureDimensionFibers_iff x).mp h.2.2.1).1
  have := geometricallyIntegral_of_smooth_geometricallyConnected x
  have := LocallyOfFiniteType.isLocallyNoetherian x
  have : IsFinite q := h.2.2.2.1
  have : Flat q := h.2.2.2.2.1
  have : Surjective q := h.2.2.2.2.2.1
  have hd : IsFiniteRelativeDivisor x I := by simpa using hI.power one_ne_zero
  intro S a M
  let p := pullback.snd x a
  let q' := normalizationBaseChange x q a
  have sq := baseChange_square x q a
  have he : q' ≫ p = pullback.snd (q ≫ x) a := by simp [q', p, normalizationBaseChange]
  have : IsFinite q' := MorphismProperty.of_isPullback sq inferInstance
  have : Flat q' := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective q' := MorphismProperty.of_isPullback sq inferInstance
  have : LocallyOfFinitePresentation q' := MorphismProperty.of_isPullback sq inferInstance
  have hy : IsReducedCurveFamily (q' ≫ p) := he.symm ▸ h.reducedCurveFamily a
  have hξ : IsSimultaneousNormalization (q' ≫ p) M.ξ := he.symm ▸ M.normalization
  have := flat_of_simultaneous hy hξ
  rw [← he, ← comap_comp, sq.w, comap_comp]
  exact (hI.1.pullback sq).admissible_of_simultaneous
    (hd.baseChange (IsPullback.of_hasPullback x a)) hy hξ

end NormalizationModuli

/-- The fine moduli scheme of simultaneous normalizations of a generically étale
finite flat cover of a smooth projective family of curves. -/
theorem normalizationModuli : NormalizationModuliStatement.{u} := by
  intro Y X A q x hA h
  have : IsProper x := h.1.isProper
  have : Smooth x := h.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian x
  have : IsFinite q := h.2.2.2.1
  have : Flat q := h.2.2.2.2.1
  obtain ⟨I, hI, -⟩ := existsUnique_discriminantDivisor h
  refine moduli_of_bound (q ≫ x) (I.comap q) ?_ ?_ (hI.admitsBound h)
  · have hd : IsFiniteRelativeDivisor x I := by simpa using hI.power one_ne_zero
    exact hd.cover q
  · rw [← idealSheaf_comap_pow]
    exact (hI.power (by decide : (2 : ℕ) ≠ 0)).cover q

end Langlands.AlgebraicGeometry
