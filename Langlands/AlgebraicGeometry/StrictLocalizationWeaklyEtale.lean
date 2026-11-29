import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationWeaklyEtale
import WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationOpenImmersion

/-!
# The strict localization of an arbitrary scheme is weakly étale

For a geometric point `s : Spec Ω ⟶ S` of an arbitrary scheme `S`, the structure morphism
`strictLocalizationToBase s : S_(s) ⟶ S` is weakly étale. The case of an affine `S` is
`AlgebraicGeometry.Scheme.weaklyEtale_strictLocalizationToBase`. In general `s` factors through an
affine open `j : Spec R ⟶ S`, the strict localizations of `S` and of `Spec R` agree
(`AlgebraicGeometry.Scheme.isIso_strictLocalizationMap_of_isOpenImmersion`), and the structure
morphism of `S_(s)` is the composite of that isomorphism, the weakly étale structure morphism of
`(Spec R)_(s')` and the open immersion `j`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A morphism from the spectrum of a field factors through an affine open immersion. -/
lemma exists_isOpenImmersion_comp_eq {S : Scheme.{u}} (s : Spec (.of Ω) ⟶ S) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ S) (_ : IsOpenImmersion j)
      (s' : Spec (.of Ω) ⟶ Spec R), s' ≫ j = s := by
  obtain ⟨R, j, hj, y, hy⟩ := Scheme.exists_Spec_apply_eq (s.base (IsLocalRing.closedPoint Ω))
  have hrange : Set.range s.base ⊆ Set.range j.base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨y, hy.trans (congrArg s.base (Subsingleton.elim _ _))⟩
  exact ⟨R, j, hj, IsOpenImmersion.lift j s hrange, IsOpenImmersion.lift_fac j s hrange⟩

/-- **The strict localization is weakly étale** over an arbitrary scheme. -/
instance weaklyEtale_strictLocalizationToBase' {S : Scheme.{u}} (s : Spec (.of Ω) ⟶ S) :
    WeaklyEtale (strictLocalizationToBase s) := by
  obtain ⟨R, j, hj, s', rfl⟩ := exists_isOpenImmersion_comp_eq s
  have := isIso_strictLocalizationMap_of_isOpenImmersion j s'
  have h : strictLocalizationToBase (s' ≫ j) =
      inv (strictLocalizationMap j s') ≫ strictLocalizationToBase s' ≫ j := by
    rw [IsIso.eq_inv_comp, strictLocalizationMap_comp_strictLocalizationToBase]
  rw [h]
  infer_instance

end AlgebraicGeometry.Scheme
