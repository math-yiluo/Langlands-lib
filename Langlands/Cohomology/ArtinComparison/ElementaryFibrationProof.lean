import Langlands.Cohomology.ArtinComparison.ElementaryFibration
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ElementaryFibrationNeighbourhoodExists
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.ElementaryFibration
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Elementary fibration neighbourhoods of complex points, from the Stacks copy

The inductive step of SGA 4, Exposé XI, Proposition 3.3, in the form
`ArtinElementaryFibrationNeighborhoodStatement`, from the copy's pointwise theorem
`Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood`. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open Langlands.AlgebraicGeometry.PointTopology (openOver)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An elementary fibration in the sense of the Stacks copy (`IsElementaryFibration`, with a
projective compactification and a reduced boundary) has the compactification data of
`HasRelativeCurveCompactification`: a projective morphism is proper, and the image of the open
immersion is the complement of the image of the boundary. -/
theorem hasRelativeCurveCompactification_of_isElementaryFibration {U S : Scheme.{0}}
    {f : U ⟶ S} (h : IsElementaryFibration f) : HasRelativeCurveCompactification f := by
  obtain ⟨Xbar, Z, j, fbar, i, hj, hjf, hsm, hproj, hirr, hi, -, hrange, hfin, het, hsurj⟩ :=
    h.exists_compactification
  refine ⟨Xbar, Z, j, i, fbar, hj, hi, hjf, ?_, hsm, isProper_of_isProjectiveMorphism fbar hproj,
    hirr, hfin, het, hsurj⟩
  rw [hrange, compl_compl]

/-- The compactification data can be precomposed with an isomorphism. -/
theorem HasRelativeCurveCompactification.precomp_iso {X X' S : Scheme} {f : X ⟶ S}
    (h : HasRelativeCurveCompactification f) (e : X' ≅ X) :
    HasRelativeCurveCompactification (e.hom ≫ f) := by
  obtain ⟨P, D, j, i, p, hj, hi, hfp, hcompl, hsm, hpr, hirr, hfin, het, hsurj⟩ := h
  refine ⟨P, D, e.hom ≫ j, i, p, inferInstance, hi, by rw [Category.assoc, hfp], ?_, hsm, hpr,
    hirr, hfin, het, hsurj⟩
  rw [← hcompl]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e.hom z, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨e.inv z, ?_⟩
    change (e.inv ≫ e.hom ≫ j) z = j z
    rw [Iso.inv_hom_id_assoc]

/-- **Elementary fibration neighbourhoods** (SGA 4, Exposé XI, Proposition 3.3, inductive step):
every complex point of an affine complex scheme smooth of relative dimension `n + 1` has a Zariski
open neighbourhood with a morphism over `ℂ`, carrying curve compactification data, to an affine
complex scheme smooth of relative dimension `n`. The point lies on the connected component through
it, which is open, integral and smooth of the same relative dimension; the copy's theorem
`Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood` applies there to the closed point
cut out by the section. -/
theorem artinElementaryFibrationNeighborhood : ArtinElementaryFibrationNeighborhoodStatement := by
  intro n X _ _ x
  let e : Spec (.of ℂ) ⟶ X.left := x.left
  have he : e ≫ X.hom = 𝟙 _ := by
    have hw := Over.w x
    change e ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) at hw
    rw [hw]
    change Spec.map (𝟙 (CommRingCat.of ℂ)) = _
    simp
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n + 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let W := Langlands.AlgebraicGeometry.connectedComponentOpen X.left
    (e (IsLocalRing.closedPoint ℂ))
  let e' : Spec (.of ℂ) ⟶ W := Langlands.AlgebraicGeometry.connectedComponentSection e
  have he'ι : e' ≫ W.ι = e := Langlands.AlgebraicGeometry.connectedComponentSection_ι e
  have : GeometricallyConnected (W.ι ≫ X.hom) :=
    Langlands.AlgebraicGeometry.geometricallyConnected_connectedComponentOpen X.hom e he
  have : IsIntegral W.toScheme :=
    Langlands.AlgebraicGeometry.isIntegral_of_smooth_geometricallyConnected (W.ι ≫ X.hom)
  have hsmW : SmoothOfRelativeDimension (n + 1) (W.ι ≫ X.hom) := by
    have h0 : SmoothOfRelativeDimension (0 + (n + 1)) (W.ι ≫ X.hom) := inferInstance
    simpa only [zero_add] using h0
  have he' : e' ≫ (W.ι ≫ X.hom) = 𝟙 _ := by rw [← Category.assoc, he'ι, he]
  have : IsClosedImmersion e' := isClosedImmersion_of_comp_eq_id (W.ι ≫ X.hom) e' he'
  let w₀ : W.toScheme := e' (IsLocalRing.closedPoint ℂ)
  have hw₀ : W.ι w₀ = e (IsLocalRing.closedPoint ℂ) := by
    rw [← he'ι]
    rfl
  have hcl : IsClosed ({w₀} : Set W.toScheme) := by
    have hr : Set.range e' = {w₀} := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
        rfl
      · rintro rfl
        exact ⟨_, rfl⟩
    rw [← hr]
    exact e'.isClosedEmbedding.isClosed_range
  obtain ⟨U', S, q, f, hxU', hf, hq, hS, -, hfq⟩ :=
    @Stacks.EtaleCohomology.existsElementaryFibrationNeighbourhood ℂ _ _ W.toScheme
      (W.ι ≫ X.hom) (n + 1) hsmW inferInstance (by omega) w₀ hcl
  refine ⟨W.ι ''ᵁ U', Over.mk q, Over.homMk ((W.ι.isoImage U').inv ≫ f) ?_, ?_, hS, ?_, ?_⟩
  · change ((W.ι.isoImage U').inv ≫ f) ≫ q = (W.ι ''ᵁ U').ι ≫ X.hom
    rw [Category.assoc, hfq, Scheme.Hom.isoImage_inv_ι_assoc]
  · exact ⟨w₀, hxU', hw₀⟩
  · simpa using hq
  · exact (hasRelativeCurveCompactification_of_isElementaryFibration hf).precomp_iso
      (W.ι.isoImage U').symm

end Langlands.Cohomology.ArtinComparison
