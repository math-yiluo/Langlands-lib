import Langlands.AlgebraicGeometry.SmoothDvrUnitOrder
import Langlands.AbelianScheme.TranslationExtensionModelStatement
import Langlands.AbelianScheme.NeronModelOfWeakNeronModelStatement
import Langlands.AnthropicFLT.Theorems.Thm_NeronModelInfra_genericFibreRestrict_injective_of_flat_of_isSeparated

/-! # Points over the generic fibre and uniqueness of extensions -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.TranslationExtension

section Points

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]

/-- The `S`-valued point over `Spec K` of the generic fibre of `Y` given by a morphism
`q : S ⟶ Y` whose composite to `Spec R` factors through `k : S ⟶ Spec K`. -/
def kpt (Y : Over (Spec (CommRingCat.of R))) {S : Scheme.{u}} (k : S ⟶ Spec (CommRingCat.of K))
    (q : S ⟶ Y.left) (hq : q ≫ Y.hom = k ≫ specGenericFibreInclusion R K) :
    Over.mk k ⟶ (Over.pullback (specGenericFibreInclusion R K)).obj Y :=
  Over.homMk (pullback.lift q k hq) (pullback.lift_snd _ _ _)

@[simp]
lemma kpt_left (Y : Over (Spec (CommRingCat.of R))) {S : Scheme.{u}}
    (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ Y.left)
    (hq : q ≫ Y.hom = k ≫ specGenericFibreInclusion R K) :
    (kpt Y k q hq).left = pullback.lift q k hq := rfl

@[simp]
lemma kpt_left_fst (Y : Over (Spec (CommRingCat.of R))) {S : Scheme.{u}}
    (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ Y.left)
    (hq : q ≫ Y.hom = k ≫ specGenericFibreInclusion R K) :
    (kpt Y k q hq).left ≫ pullback.fst Y.hom (specGenericFibreInclusion R K) = q :=
  pullback.lift_fst _ _ _

lemma kpt_congr (Y : Over (Spec (CommRingCat.of R))) {S : Scheme.{u}}
    (k : S ⟶ Spec (CommRingCat.of K)) {q q' : S ⟶ Y.left} (h : q = q')
    (hq : q ≫ Y.hom = k ≫ specGenericFibreInclusion R K)
    (hq' : q' ≫ Y.hom = k ≫ specGenericFibreInclusion R K) :
    kpt Y k q hq = kpt Y k q' hq' := by
  subst h; rfl

lemma eq_kpt (Y : Over (Spec (CommRingCat.of R))) {S : Scheme.{u}}
    {k : S ⟶ Spec (CommRingCat.of K)}
    (φ : Over.mk k ⟶ (Over.pullback (specGenericFibreInclusion R K)).obj Y) :
    φ = kpt Y k (φ.left ≫ pullback.fst Y.hom (specGenericFibreInclusion R K))
      (by
        have h : φ.left ≫ pullback.snd Y.hom (specGenericFibreInclusion R K) = k := Over.w φ
        rw [Category.assoc, pullback.condition, ← Category.assoc, h]) := by
  have h : φ.left ≫ pullback.snd Y.hom (specGenericFibreInclusion R K) = k := Over.w φ
  ext
  apply pullback.hom_ext
  · simp only [kpt_left, pullback.lift_fst]
  · simp only [kpt_left, pullback.lift_snd, h]

lemma kpt_comp (Y : Over (Spec (CommRingCat.of R))) {S S' : Scheme.{u}}
    (k : S ⟶ Spec (CommRingCat.of K)) (q : S ⟶ Y.left)
    (hq : q ≫ Y.hom = k ≫ specGenericFibreInclusion R K) (g : S' ⟶ S) :
    Over.homMk (U := Over.mk (g ≫ k)) (V := Over.mk k) g rfl ≫ kpt Y k q hq =
      kpt Y (g ≫ k) (g ≫ q) (by rw [Category.assoc, hq, Category.assoc]) := by
  ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Over.homMk_left, kpt_left, Category.assoc, pullback.lift_fst]
  · simp only [Over.comp_left, Over.homMk_left, kpt_left, Category.assoc, pullback.lift_snd]

end Points

section Uniqueness

variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Two morphisms over `Spec R` from a flat `R`-scheme to a separated `R`-scheme agree if
they agree on all points over `Spec K`. -/
theorem ext_of_generic {T A : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {f : A ⟶ Spec (CommRingCat.of R)} [Flat t] [IsSeparated f] {φ ψ : T ⟶ A}
    (hφ : φ ≫ f = t) (hψ : ψ ≫ f = t)
    (h : ∀ (S : Scheme.{u}) (k : S ⟶ Spec (CommRingCat.of K)) (p : S ⟶ T),
      p ≫ t = k ≫ specGenericFibreInclusion R K → p ≫ φ = p ≫ ψ) :
    φ = ψ := by
  have := genericFibreRestrict_injective_of_flat_of_isSeparated R K f t
    (a₁ := ⟨φ, hφ⟩) (a₂ := ⟨ψ, hψ⟩) (by
      apply Subtype.ext
      apply pullback.hom_ext
      · simp only [genericFibreRestrict, pullback.lift_fst]
        exact h _ _ _ pullback.condition
      · simp only [genericFibreRestrict, pullback.lift_snd])
  exact congrArg Subtype.val this

end Uniqueness

end Langlands.AbelianScheme.TranslationExtension
