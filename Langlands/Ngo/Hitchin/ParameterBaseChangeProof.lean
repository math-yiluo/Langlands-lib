import Langlands.Ngo.Hitchin.ParameterBaseChange

/-! # Base change of the open of generically regular parameters -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

universe u

namespace Langlands.Ngo.Hitchin

variable {B₀ B : Scheme.{u}} {X₀ : Over B₀} {X : Over B}
  {C₀ : Over X₀.left} {A₀ : Over B₀} {A : Over B}

/-- The identification of curve families preserves the projection to `A`.
Pasting with the change of parameters gives the comparison over `f`. -/
theorem changedParameter_compares {b : B ⟶ B₀} {q : X.left ⟶ X₀.left}
    (h : IsPullback q X.hom X₀.hom b) (f : (Over.map b).obj A ⟶ A₀)
    (a₀ : Parameter X₀ C₀ A₀) :
    ComparesParameters a₀ (changedParameter h f a₀) (pullback.fst C₀.hom q) f.left
      (changedFamilyMap h f) := by
  constructor
  · have hi : IsPullback (WeilRestrictionBaseChange.testIso h A).hom.left (projection X A)
        (projection X₀ ((Over.map b).obj A)) (𝟙 A.left) := by
      apply IsPullback.of_horiz_isIso
      constructor
      rw [Category.comp_id]
      exact WeilRestrictionBaseChange.testIso_hom_fst h A
    have hs := hi.paste_horiz (family_isPullback X₀ f)
    rw [Category.id_comp] at hs
    exact hs
  · unfold changedFamilyMap
    rw [Category.assoc]
    exact congrArg (fun g => g.left)
      (((Over.mapPullbackAdj q).homEquiv (family X A) C₀).symm_apply_apply
        ((WeilRestrictionBaseChange.testIso h A).hom ≫ (Over.pullback X₀.hom).map f ≫ a₀))

/-- In a cartesian comparison, the locus of fibres meeting the chosen open
pulls back along the map of parameter schemes. -/
theorem ComparesParameters.genericallyRegular_eq [Smooth X₀.hom] [Smooth X.hom]
    {C : Over X.left} {a₀ : Parameter X₀ C₀ A₀} {a : Parameter X C A}
    {p : C.left ⟶ C₀.left} {s : A.left ⟶ A₀.left}
    {t : (family X A).left ⟶ (family X₀ A₀).left}
    (hc : ComparesParameters a₀ a p s t) (rs₀ : C₀.left.Opens) :
    genericallyRegular X (p ⁻¹ᵁ rs₀) a = s ⁻¹ᵁ genericallyRegular X₀ rs₀ a₀ := by
  have ho : regularOpen X (p ⁻¹ᵁ rs₀) a = t ⁻¹ᵁ regularOpen X₀ rs₀ a₀ := by
    unfold regularOpen
    rw [← Scheme.Hom.comp_preimage, hc.parameter_eq, Scheme.Hom.comp_preimage]
  apply TopologicalSpace.Opens.ext
  change projection X A '' (regularOpen X (p ⁻¹ᵁ rs₀) a : Set (family X A).left) = _
  rw [ho]
  exact Scheme.image_preimage_eq_of_isPullback hc.cartesian (regularOpen X₀ rs₀ a₀)

/-- The comparison of parameters, generic opens and their open subschemes
under a cartesian change of curve. -/
theorem parameterBaseChange : ParameterBaseChangeStatement.{u} := by
  intro B₀ B X₀ X _ _ b q h C₀ A₀ A f a₀ rs₀ p rs a
  have hc := changedParameter_compares h f a₀
  have he : genericallyRegular X rs a = f.left ⁻¹ᵁ genericallyRegular X₀ rs₀ a₀ :=
    hc.genericallyRegular_eq rs₀
  refine ⟨hc, he, ?_⟩
  let U₀ := genericallyRegular X₀ rs₀ a₀
  change ∃! r : (genericallyRegular X rs a).toScheme ⟶ U₀.toScheme,
    IsPullback r (genericallyRegular X rs a).ι U₀.ι f.left ∧
    (IsPullback f.left A.hom A₀.hom b → IsIntegralHom b → Surjective b →
      IsIntegralHom r ∧ Surjective r)
  rw [he]
  have hr := isPullback_morphismRestrict f.left U₀
  refine ⟨_, ⟨hr, ?_⟩, ?_⟩
  · intro hf hi hs
    have hb := (hr.paste_vert hf).flip
    exact ⟨MorphismProperty.of_isPullback hb hi, MorphismProperty.of_isPullback hb hs⟩
  · intro r hr'
    exact (cancel_mono U₀.ι).mp (hr'.1.w.trans hr.w.symm)

end Langlands.Ngo.Hitchin
