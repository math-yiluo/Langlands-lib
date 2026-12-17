import Langlands.GroupScheme.SectionStabilizerExtension
import Langlands.GroupScheme.SectionStabilizerComparisonProof
import Langlands.AlgebraicGeometry.FlatHartogsProof

/-! # Extending the section comparison as a homomorphism -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Extend homomorphisms of affine groups across codimension at least two
on the base, assuming flatness only on the source. -/
theorem bijective_baseChange_of_codim_two {S : Scheme.{u}}
    [IsAffine S] [IsIntegral S] [IsLocallyNoetherian S] [IsIntegrallyClosed Γ(S, ⊤)]
    (U : S.Opens) (hc : ∀ x : S, x ∉ U → 2 ≤ ringKrullDim (S.presheaf.stalk x))
    (H K : GroupScheme S) [IsAffineHom H.X.hom] [Flat H.X.hom] [IsAffineHom K.X.hom] :
    Function.Bijective ((baseChange U.ι).map : (H ⟶ K) →
      ((baseChange U.ι).obj H ⟶ (baseChange U.ι).obj K)) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsAffine K.X.left := isAffine_of_isAffineHom K.X.hom
  obtain ⟨hd, _, hb⟩ := Langlands.AlgebraicGeometry.flatHartogs U hc
  constructor
  · intro f g he
    apply Grp.hom_ext
    apply (hb H.X K.X).injective
    exact congrArg (fun h => h.hom.hom) he
  · intro g
    obtain ⟨f, hf⟩ := (hb H.X K.X).surjective g.hom.hom
    have : IsMonHom f := by
      apply isMonHom_of_schematicBaseChange U.ι H K
      rw [hf]
      exact g.hom.isMonHom_hom
    exact ⟨Grp.homMk f, Grp.hom_ext _ _ hf⟩

namespace ActionStabilizer

open SchemeAction

/-- The universal stabilizer is affine over the action space. -/
theorem isAffineHom_stabilizerGroup {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S}
    [IsAffineHom G.X.hom] [IsSeparated Z.hom] (b : SchemeAction G Z) :
    IsAffineHom (stabilizerGroup b).X.hom := by
  have : IsClosedImmersion (stabilizerHom b).hom.hom.left := isClosedSubgroup_stabilizerHom b
  have : IsAffineHom ((baseChange Z.hom).obj G).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom Z.hom) inferInstance
  rw [← (stabilizerHom b).hom.hom.w]
  infer_instance

theorem IsSectionExtension.isIso {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z} {U : Z.left.Opens}
    {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    (hf : IsSectionExtension b χ ε U f) : IsIso ((baseChange U.ι).map f) := by
  obtain ⟨e, _, he⟩ := hf
  rw [he]
  let d := Descent.pullbackComparison χ.left U.ι (openSubschemeι U ≫ χ).left rfl
    (fibreGroup b ε)
  exact (d ≪≫ e).isIso_hom

theorem sectionStabilizerExtension : SectionStabilizerExtensionStatement.{u} := by
  intro S G Z C _ _ _ _ _ _ b χ ε U p _ _ _ hχ hε hp hc D j _ _ hj
  have : Smooth (openSubschemeι U).left := inferInstanceAs (Smooth U.ι)
  obtain ⟨hs, _, _, _, e, he, hu⟩ :=
    sectionStabilizerComparison b χ ε (openSubschemeι U) p hχ hε hp j hj
  have : IsAffineHom (stabilizerGroup b).X.hom := isAffineHom_stabilizerGroup b
  have : IsAffineHom (fibreGroup b ε).X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (stabilizerGroup b).X.hom ε.left) inferInstance
  let H := (baseChange χ.left).obj (fibreGroup b ε)
  have : IsAffineHom H.X.hom :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (fibreGroup b ε).X.hom χ.left) inferInstance
  have : Flat H.X.hom :=
    inferInstanceAs (Flat (pullback.snd (fibreGroup b ε).X.hom χ.left))
  let d := Descent.pullbackComparison χ.left U.ι (openSubschemeι U ≫ χ).left rfl
    (fibreGroup b ε)
  have hb := bijective_baseChange_of_codim_two U hc H (stabilizerGroup b)
  obtain ⟨f, hf⟩ := hb.surjective (d.hom ≫ e.hom)
  refine ⟨f, ⟨e, he, hf⟩, ?_⟩
  rintro g ⟨e', he', hg⟩
  apply hb.injective
  rw [hg, hf, hu e' he']
  rfl

end ActionStabilizer
end Langlands.GroupScheme
