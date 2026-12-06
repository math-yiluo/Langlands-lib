import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Sections
import WeilConjectures.TraceFormula.WeilScalarUnit
import WeilConjectures.WeilObject.Sheaf.EndTensorUnit

/-!
# Pulling back global sections multiplied by scalars

For a condensed coefficient ring `Λ` and a module object `N` over `condensedRingObj Λ B` on the
pro-étale site of a scheme `B`, a global section of the pullback along `b : T ⟶ B` is a morphism
`w : 𝟙 ⟶ b^* N` from the monoidal unit. `upperStarSectionMap Λ a h N w` (module
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Sections`) pulls it back along
`a : S ⟶ T` with `h : a ≫ b = t`. This file proves:

* `upperStarSectionMap_unit_comp`: pulling back `f ≫ w`, for an endomorphism `f` of the unit,
  gives the conjugate of `a^* f` by the unit isomorphism `ε : 𝟙 ≅ a^* 𝟙`, followed by the pullback
  of `w`;
* `isIso_upperStarSectionMap`: the pullback of an isomorphism is an isomorphism;
* `εIso_hom_comp_map_comp_εIso_inv_eq`: descent of a scalar. Let `m ≫ a = a` on `Y` and
  `p : Z ⟶ Y`, `g : Z ⟶ Z` with `g ≫ p = p ≫ m`. If pulling back the section `p^* w` along `g`
  multiplies it by `s`, then the endomorphism `m^* w ∘ w⁻¹` of the unit on `Y`, pulled back
  along `p` and conjugated by `ε`, is `s`;
* `bijective_scalarEndRingHom`: on `Spec Ω`, `Ω` a separably closed field, every endomorphism
  of the unit of `ℚ̄_ℓ`-module objects is the multiplication by a unique constant `c ∈ ℚ̄_ℓ`;
* `eq_scalarEndRingHom_of_εIso_conj`: if the scalars are onto on `Y` and injective on `Z`, an
  endomorphism `d` of the unit on `Y` whose pullback along `p : Z ⟶ Y` is the multiplication by
  `c` is itself the multiplication by `c`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.AlgebraicGeometry

section General

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Pulling back the section `f ≫ w`, for an endomorphism `f` of the unit, gives the conjugate
`ε ≫ a^* f ≫ ε⁻¹` of `a^* f` by the unit isomorphism of `a^*`, followed by the pullback of `w`. -/
theorem upperStarSectionMap_unit_comp {S T B : Scheme.{u}} (a : S ⟶ T) {b : T ⟶ B} {t : S ⟶ B}
    (h : a ≫ b = t)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))
    (f : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T)) ⟶ 𝟙ₘ) (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    upperStarSectionMap Λ a h N (f ≫ w) =
      ((Functor.Monoidal.εIso (a)^*⟦Λ⟧).hom ≫ (a)^*⟦Λ⟧.map f ≫
        (Functor.Monoidal.εIso (a)^*⟦Λ⟧).inv) ≫ upperStarSectionMap Λ a h N w := by
  rw [upperStarSectionMap, upperStarSectionMap, Functor.map_comp]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_assoc]

/-- The pullback of a section that is an isomorphism is an isomorphism. -/
instance isIso_upperStarSectionMap {S T B : Scheme.{u}} (a : S ⟶ T) {b : T ⟶ B} {t : S ⟶ B}
    (h : a ≫ b = t)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))
    (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) [IsIso w] : IsIso (upperStarSectionMap Λ a h N w) := by
  unfold upperStarSectionMap
  infer_instance

/-- **Descent of a scalar along a map of fixed points.** Let `m ≫ a = a`, `p : Z ⟶ Y`, `g : Z ⟶ Z`
with `g ≫ p = p ≫ m` and `p ≫ a = x`, `g ≫ x = x`. Let `w : 𝟙 ⟶ a^* N` be an isomorphism. If
pulling back the section `p^* w` along `g` multiplies it by the endomorphism `s` of the unit,
then the endomorphism `m^* w ≫ w⁻¹` of the unit on `Y`, pulled back along `p` and conjugated by
the unit isomorphism of `p^*`, is `s`. -/
theorem εIso_hom_comp_map_comp_εIso_inv_eq {Y Z B : Scheme.{u}} {a : Y ⟶ B} {m : Y ⟶ Y}
    (h : m ≫ a = a) {p : Z ⟶ Y} {g : Z ⟶ Z} {x : Z ⟶ B} (hx : p ≫ a = x) (hg : g ≫ x = x)
    (hpg : g ≫ p = p ≫ m)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))
    (w : 𝟙ₘ ⟶ (a)^*⟦Λ⟧.obj N) [IsIso w]
    (s : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z)) ⟶ 𝟙ₘ)
    (hs : upperStarSectionMap Λ g hg N (upperStarSectionMap Λ p hx N w) =
      s ≫ upperStarSectionMap Λ p hx N w) :
    (Functor.Monoidal.εIso (p)^*⟦Λ⟧).hom ≫ (p)^*⟦Λ⟧.map (upperStarSectionMap Λ m h N w ≫ inv w) ≫
        (Functor.Monoidal.εIso (p)^*⟦Λ⟧).inv = s := by
  have h₁ : (g ≫ p) ≫ a = x := by rw [Category.assoc, hx, hg]
  have h₂ : (p ≫ m) ≫ a = x := by rw [Category.assoc, h, hx]
  have e₁ := upperStarSectionMap_upperStarSectionMap Λ g p hx hg h₁ N w
  have e₂ := upperStarSectionMap_congr Λ hpg h₁ h₂ N w
  have e₃ := upperStarSectionMap_upperStarSectionMap Λ p m h hx h₂ N w
  have e₄ : upperStarSectionMap Λ m h N w = (upperStarSectionMap Λ m h N w ≫ inv w) ≫ w := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [e₄, upperStarSectionMap_unit_comp] at e₃
  rw [← cancel_mono (upperStarSectionMap Λ p hx N w), ← hs, e₁, e₂, ← e₃]

end General

section Scalar

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- On the spectrum of a separably closed field `Ω`, the action `scalarEndRingHom` of the constants
`ℚ̄_ℓ` on the unit of `ℚ̄_ℓ`-module objects is bijective; it is inverse to
`endTensorUnitRingEquiv ℓ Ω`. -/
theorem bijective_scalarEndRingHom (Ω : Type u) [Field Ω] [IsSepClosed Ω] :
    Function.Bijective (scalarEndRingHom ℓ (Spec (.of Ω))) := by
  have h : ⇑(scalarEndRingHom ℓ (Spec (.of Ω))) = (endTensorUnitRingEquiv ℓ Ω).symm := by
    funext c
    apply (endTensorUnitRingEquiv ℓ Ω).injective
    rw [endTensorUnitRingEquiv_scalarEndRingHom, RingEquiv.apply_symm_apply]
  rw [h]
  exact (endTensorUnitRingEquiv ℓ Ω).symm.bijective

/-- Let `p : Z ⟶ Y` be such that every endomorphism of the unit on `Y` is a constant scalar and
constant scalars act injectively on the unit on `Z`. If the pullback along `p` of an
endomorphism `d` of the unit on `Y`, conjugated by the unit isomorphism, is the multiplication by
`c`, then `d` is the multiplication by `c`. -/
theorem eq_scalarEndRingHom_of_εIso_conj {Y Z : Scheme.{u}} (p : Z ⟶ Y) (c : PadicAlgCl ℓ)
    (hY : Function.Surjective (scalarEndRingHom ℓ Y))
    (hZ : Function.Injective (scalarEndRingHom ℓ Z))
    (d : (𝟙ₘ : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)) ⟶ 𝟙ₘ)
    (hd : (Functor.Monoidal.εIso (p)^*⟦Profinite.padicAlgClRingObj ℓ⟧).hom ≫
        (p)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map d ≫
        (Functor.Monoidal.εIso (p)^*⟦Profinite.padicAlgClRingObj ℓ⟧).inv =
      (scalarEndRingHom ℓ Z c).asHom) :
    d = (scalarEndRingHom ℓ Y c).asHom := by
  obtain ⟨c', hc'⟩ := hY (End.of d)
  have hd' : d = (scalarEndRingHom ℓ Y c').asHom := by rw [hc']
  have h₂ : (scalarEndRingHom ℓ Z c').asHom = (scalarEndRingHom ℓ Z c).asHom := by
    rw [← εIso_hom_comp_map_scalarEndRingHom_comp_εIso_inv ℓ p c', ← hd, hd']
  rw [hd', hZ (End.ext h₂)]

end Scalar

end Langlands.AlgebraicGeometry
