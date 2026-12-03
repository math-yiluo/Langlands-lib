import Langlands.AlgebraicGeometry.Descent.LocallyQuasiFiniteDescent.FlatImage
import Langlands.AlgebraicGeometry.AlgebraicSpace.SmoothRelationQuotientStatement

/-! # The surjection to the open image of a flat map -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace Langlands.AlgebraicGeometry.LocallyQuasiFiniteDescent

open AlgebraicSpace AlgebraicSpace.OpenSubfunctorImages

variable {S : Scheme.{u}} {F G : Presheaf S}

/-- A representably smooth transformation is representably flat and locally of
finite presentation. -/
theorem flatLFP_relative_of_isSmooth {a : G ⟶ F} (ha : IsSmooth a) :
    (flatLFP S).relative (schemeYoneda S) a :=
  ⟨ha.1, fun {_ _} g b p sq => by
    have : Smooth p.left := ha.projection g b p sq
    exact ⟨inferInstanceAs (Flat p.left), inferInstanceAs (LocallyOfFinitePresentation p.left)⟩⟩

/-- A flat morphism locally of finite presentation that is locally surjective in
the fppf topology is surjective on points. -/
private theorem scheme_surjective_of_flat_isLocallySurjective {P T : Over S}
    (p : P ⟶ T) [Flat p.left] [LocallyOfFinitePresentation p.left]
    (hp : CategoryTheory.Presheaf.IsLocallySurjective (fppfTopology S)
      ((schemeYoneda S).map p)) : Surjective p.left := by
  have htop := (CategoryTheory.Presheaf.isLocallySurjective_iff_range_sheafify_eq_top'
    (fppfTopology S) ((schemeYoneda S).map p)).mp hp
  have hi : ULift.up (𝟙 T) ∈
      (Subfunctor.range ((schemeYoneda S).map (flatImageι p))).obj (op T) := by
    rw [← sheafify_range_schemeYoneda_map_of_flat, htop]
    trivial
  obtain ⟨b, hb⟩ := hi
  have hfac : b.down ≫ flatImageι p = 𝟙 T := congrArg ULift.down hb
  constructor
  intro t
  change t ∈ Set.range p.left
  rw [← range_flatImageι p]
  exact ⟨b.down.left t, congrArg (fun f : T ⟶ T => f.left t) hfac⟩

/-- The canonical map to the fppf sheafified image of a representably flat
morphism locally of finite presentation is geometrically surjective. -/
theorem isSurjective_toRangeSheafify_of_flat (a : G ⟶ F)
    (ha : (flatLFP S).relative (schemeYoneda S) a) :
    IsSurjective (Subfunctor.toRangeSheafify (fppfTopology S) a) := by
  let := MorphismProperty.relative_isStableUnderBaseChange (F := schemeYoneda S) (flatLFP S)
  have h : (flatLFP S).relative (schemeYoneda S) (Subfunctor.toRangeSheafify (fppfTopology S) a) :=
    MorphismProperty.of_isPullback (toRangeSheafify_isPullback a) ha
  refine ⟨h.1, fun {_ _} g b p sq => ?_⟩
  obtain ⟨hpFlat, hpLFP⟩ := h.2 g b p sq
  have : Flat p.left := hpFlat
  have : LocallyOfFinitePresentation p.left := hpLFP
  exact scheme_surjective_of_flat_isLocallySurjective p
    (isLocallySurjective_of_isPullback sq inferInstance)

end Langlands.AlgebraicGeometry.LocallyQuasiFiniteDescent
