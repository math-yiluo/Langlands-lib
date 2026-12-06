import Langlands.AlgebraicGeometry.ResolutionAffineGluing
import Langlands.AlgebraicGeometry.ResolutionComponents
import Langlands.AlgebraicGeometry.ResolutionOfSingularities
import Langlands.AlgebraicGeometry.SmoothStalkDomain

/-! # Reduction of resolution of singularities to integral schemes -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

private noncomputable def emptySmoothLocusResolution {k : Type u} [Field k]
    {X : Scheme.{u}} [IsEmpty X] (f : X ⟶ Spec (.of k)) [LocallyOfFinitePresentation f] :
    SmoothLocusResolution f where
  source := X
  hom := 𝟙 X
  smooth := inferInstance
  proper := inferInstance
  isIso_restrict := inferInstance
  dense_preimage x := isEmptyElim x

/-- Compatible resolutions of the nonempty affine opens give a resolution of the scheme.
The resolution over an empty open is its identity morphism. -/
noncomputable def SmoothLocusResolution.ofNonemptyAffineOpens
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFinitePresentation f]
    (model : ∀ (U : X.affineOpens) [Nonempty U.1.toScheme],
      SmoothLocusResolution (U.1.ι ≫ f))
    (hCompatible : ∀ {U V : X.affineOpens} [Nonempty U.1.toScheme] [Nonempty V.1.toScheme]
      (hUV : U ≤ V), ∃ (i : (model U).source ⟶ (model V).source),
        IsPullback i (model U).hom (model V).hom (X.homOfLE hUV)) :
    SmoothLocusResolution f := by
  classical
  let allModels (U : X.affineOpens) : SmoothLocusResolution (U.1.ι ≫ f) :=
    if h : Nonempty U.1.toScheme then model U
    else
      letI : IsEmpty U.1.toScheme := not_nonempty_iff.mp h
      emptySmoothLocusResolution (U.1.ι ≫ f)
  refine SmoothLocusResolution.ofAffineOpens f allModels ?_ ?_
  · intro U
    let R := allModels U
    let g := R.hom ≫ U.1.ι ≫ f
    have : Smooth g := R.smooth
    apply +allowSynthFailures isReduced_of_isReduced_stalk
    intro x
    have : x ∈ g.smoothLocus := by rw [g.smoothLocus_eq_top]; trivial
    have := isDomain_stalk_of_mem_smoothLocus g this
    infer_instance
  · intro U V hUV
    by_cases hU : Nonempty U.1.toScheme
    · have hV : Nonempty V.1.toScheme := hU.map (X.homOfLE hUV)
      dsimp only [allModels]
      rw [dite_eq_left hU, dite_eq_left hV]
      exact hCompatible hUV
    · have : IsEmpty U.1.toScheme := not_nonempty_iff.mp hU
      have : IsEmpty (allModels U).source := by
        dsimp only [allModels]
        rw [dite_eq_right hU]
        exact ‹IsEmpty U.1.toScheme›
      let g := (allModels V).hom
      let j := X.homOfLE hUV
      let P : Scheme.{u} := pullback g j
      have : IsEmpty P := (pullback.snd g j).base.hom.1.isEmpty
      let A : IsInitial (allModels U).source := isInitialOfIsEmpty
      let B : IsInitial P := isInitialOfIsEmpty
      exact ⟨A.to _, IsPullback.of_iso_pullback ⟨A.hom_ext _ _⟩ (A.uniqueUpToIso B)
        (A.hom_ext _ _) (A.hom_ext _ _)⟩

/-- Smooth-locus resolutions of integral schemes of finite type over `ℂ` imply resolution of
singularities over `ℂ`. -/
theorem resolutionOfSingularities_of_integral
    (resolve : ∀ {X : Scheme} [IsIntegral X] (f : X ⟶ Spec (.of ℂ))
      [LocallyOfFiniteType f] [QuasiCompact f], Nonempty (SmoothLocusResolution f)) :
    ResolutionOfSingularitiesStatement := by
  intro P _ _
  let R := SmoothLocusResolution.ofIntegral P.hom
    (fun _ hx ↦ isDomain_stalk_of_mem_smoothLocus P.hom hx)
    (fun f ↦ Classical.choice (resolve f))
  refine ⟨Over.mk (R.hom ≫ P.hom), R.smooth, Over.homMk R.hom rfl, R.proper, ?_⟩
  intro U _
  exact R.resolutionClauses U

end Langlands.AlgebraicGeometry
