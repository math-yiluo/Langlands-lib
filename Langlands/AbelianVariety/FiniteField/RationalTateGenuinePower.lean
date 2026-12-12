import Langlands.AbelianVariety.FiniteField.RationalTateTransport
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange
import Langlands.AbelianScheme.FiniteFieldHomDescent
import Langlands.FieldTheory.FiniteIntermediateField

/-! # Tate intertwiners of powers of genuine Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

set_option quotPrecheck false

namespace Langlands.AbelianScheme

open AbelianVariety Tate.PrimeAdic

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k] [IsAlgClosure F k]
variable (A B : AbelianScheme (Spec (.of F))) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "geom" A:max => (baseChange (baseMap F k)).obj A
local notation "test" => Over.mk (𝟙 (Spec (.of k)))
local notation "Φ" A:max => baseChangedFieldFrobenius (L := k) A

private theorem rationalTestIso_map {S : Scheme.{u}} {U V : Over S}
    {X : AbelianScheme S} (e : U ≅ V) (f : X ⟶ X) (x : Rational X V ℓ) :
    rationalTestIso X ℓ e (rationalMap V ℓ f x) =
      rationalMap U ℓ f (rationalTestIso X ℓ e x) :=
  GroupScheme.Tate.PrimeAdic.rationalTestRestrict_map ℓ e.hom (groupHom f) x

private theorem rationalSchemeIso_intertwines {S : Scheme.{u}} {X Y : AbelianScheme S}
    (U : Over S) (e : X ≅ Y) {f : X ⟶ X} {g : Y ⟶ Y} (h : f ≫ e.hom = e.hom ≫ g)
    (x : Rational X U ℓ) :
    rationalSchemeIso ℓ U e (rationalMap U ℓ f x) =
      rationalMap U ℓ g (rationalSchemeIso ℓ U e x) := by
  have he := congrArg (fun q => rationalMap U ℓ q x) h
  simpa only [rationalSchemeIso_apply, rationalMap_comp, LinearMap.comp_apply] using he

private theorem trans_intertwines {R V₀ V₁ V₂ V₃ : Type*} [CommRing R]
    [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [Module R V₀] [Module R V₁] [Module R V₂] [Module R V₃]
    (e₀ : V₀ ≃ₗ[R] V₁) (e₁ : V₁ ≃ₗ[R] V₂) (e₂ : V₂ ≃ₗ[R] V₃)
    {a₀ : Module.End R V₀} {a₁ : Module.End R V₁}
    {a₂ : Module.End R V₂} {a₃ : Module.End R V₃}
    (h₀ : ∀ x, e₀ (a₀ x) = a₁ (e₀ x)) (h₁ : ∀ x, e₁ (a₁ x) = a₂ (e₁ x))
    (h₂ : ∀ x, e₂ (a₂ x) = a₃ (e₂ x)) (x : V₀) :
    (e₀.trans (e₁.trans e₂)) (a₀ x) = a₃ ((e₀.trans (e₁.trans e₂)) x) := by
  simp only [LinearEquiv.trans_apply, h₀, h₁, h₂]

private def pullbackTateEquiv {S S' : Scheme.{u}} (b : S' ⟶ S)
    {X : AbelianScheme S'} {Y : AbelianScheme S} {U : Over S'} {V : Over S}
    (i : X ≅ (baseChange b).obj Y) (t : V ≅ (Over.map b).obj U) :
    Rational X U ℓ ≃ₗ[ℚ_[ℓ]] Rational Y V ℓ :=
  (rationalSchemeIso ℓ U i).trans
    ((Tate.PrimeAdic.rationalBaseChange b Y U ℓ).trans (rationalTestIso Y ℓ t))

private theorem pullbackTateEquiv_intertwines {S S' : Scheme.{u}} (b : S' ⟶ S)
    {X : AbelianScheme S'} {Y : AbelianScheme S} {U : Over S'} {V : Over S}
    (i : X ≅ (baseChange b).obj Y) (t : V ≅ (Over.map b).obj U)
    (f : X ⟶ X) (g : Y ⟶ Y) (h : f ≫ i.hom = i.hom ≫ (baseChange b).map g)
    (x : Rational X U ℓ) :
    pullbackTateEquiv ℓ b i t (rationalMap U ℓ f x) =
      rationalMap V ℓ g (pullbackTateEquiv ℓ b i t x) :=
  trans_intertwines (rationalSchemeIso ℓ U i) (Tate.PrimeAdic.rationalBaseChange b Y U ℓ)
    (rationalTestIso Y ℓ t) (rationalSchemeIso_intertwines ℓ U i h)
    (Tate.PrimeAdic.rationalBaseChange_map b U ℓ g) (rationalTestIso_map ℓ t g) x

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackTate_intertwiners_le_range {S S' : Scheme.{u}} (b : S' ⟶ S)
    {X₀ X₁ : AbelianScheme S'} {Y₀ Y₁ : AbelianScheme S} {U : Over S'} {V : Over S}
    (i : X₀ ≅ (baseChange b).obj Y₀) (j : X₁ ≅ (baseChange b).obj Y₁) (t : V ≅ (Over.map b).obj U)
    (f₀ : X₀ ⟶ X₀) (f₁ : X₁ ⟶ X₁) (g₀ : Y₀ ⟶ Y₀) (g₁ : Y₁ ⟶ Y₁)
    (h₀ : f₀ ≫ i.hom = i.hom ≫ (baseChange b).map g₀)
    (h₁ : f₁ ≫ j.hom = j.hom ≫ (baseChange b).map g₁)
    (hrange : linearIntertwiners (rationalMap V ℓ g₀) (rationalMap V ℓ g₁) ≤
      (extendRationalTateHomMapAt Y₀ Y₁ ℓ V).range) :
    linearIntertwiners (rationalMap U ℓ f₀) (rationalMap U ℓ f₁) ≤
      (extendRationalTateHomMapAt X₀ X₁ ℓ U).range := by
  let e₀ := pullbackTateEquiv ℓ b i t
  let e₁ := pullbackTateEquiv ℓ b j t
  let C : (Rational X₀ U ℓ →ₗ[ℚ_[ℓ]] Rational X₁ U ℓ) ≃ₗ[ℚ_[ℓ]]
      (Rational Y₀ V ℓ →ₗ[ℚ_[ℓ]] Rational Y₁ V ℓ) :=
    LinearEquiv.arrowCongr e₀ e₁
  intro m hm
  have hCm : C m ∈ linearIntertwiners (rationalMap V ℓ g₀) (rationalMap V ℓ g₁) := by
    apply mem_linearIntertwiners_iff.mpr
    intro x
    obtain ⟨y, rfl⟩ := e₀.surjective x
    change e₁ (m (e₀.symm (rationalMap V ℓ g₀ (e₀ y)))) =
      rationalMap V ℓ g₁ (e₁ (m (e₀.symm (e₀ y))))
    rw [← pullbackTateEquiv_intertwines ℓ b i t f₀ g₀ h₀ y,
      e₀.symm_apply_apply, e₀.symm_apply_apply, mem_linearIntertwiners_iff.mp hm,
      pullbackTateEquiv_intertwines ℓ b j t f₁ g₁ h₁]
  obtain ⟨z, hz⟩ := hrange hCm
  let Y₀' := (baseChange b).obj Y₀
  let Y₁' := (baseChange b).obj Y₁
  let z₁ := (rationalBaseChangeHom b).baseChange ℚ_[ℓ] z
  let z₂ := (((comp0 X₀ Y₁' X₁).flip (homToHom0 j.inv)).comp
        (comp0 X₀ Y₀' Y₁' (homToHom0 i.hom))).baseChange ℚ_[ℓ] z₁
  refine ⟨z₂, C.injective ?_⟩
  let C₀ : (Rational X₀ U ℓ →ₗ[ℚ_[ℓ]] Rational X₁ U ℓ) ≃ₗ[ℚ_[ℓ]]
      (Rational Y₀' U ℓ →ₗ[ℚ_[ℓ]] Rational Y₁' U ℓ) :=
    LinearEquiv.arrowCongr (rationalSchemeIso ℓ U i) (rationalSchemeIso ℓ U j)
  let C₁ : (Rational Y₀' U ℓ →ₗ[ℚ_[ℓ]] Rational Y₁' U ℓ) ≃ₗ[ℚ_[ℓ]]
      (Rational Y₀ ((Over.map b).obj U) ℓ →ₗ[ℚ_[ℓ]] Rational Y₁ ((Over.map b).obj U) ℓ) :=
    LinearEquiv.arrowCongr (Tate.PrimeAdic.rationalBaseChange b Y₀ U ℓ)
      (Tate.PrimeAdic.rationalBaseChange b Y₁ U ℓ)
  let C₂ : (Rational Y₀ ((Over.map b).obj U) ℓ →ₗ[ℚ_[ℓ]] Rational Y₁ ((Over.map b).obj U) ℓ)
      ≃ₗ[ℚ_[ℓ]] (Rational Y₀ V ℓ →ₗ[ℚ_[ℓ]] Rational Y₁ V ℓ) :=
    LinearEquiv.arrowCongr (rationalTestIso Y₀ ℓ t) (rationalTestIso Y₁ ℓ t)
  have hscheme : C₀.symm (extendRationalTateHomMapAt Y₀' Y₁' ℓ U z₁) =
      extendRationalTateHomMapAt X₀ X₁ ℓ U z₂ :=
    extendRationalTateHomMapAt_congr_scheme ℓ U i.symm j.symm z₁
  have hpullback : C₁ (extendRationalTateHomMapAt Y₀' Y₁' ℓ U z₁) =
      extendRationalTateHomMapAt Y₀ Y₁ ℓ ((Over.map b).obj U) z :=
    extendRationalTateHomMapAt_baseChange ℓ b U z
  have htest : C₂ (extendRationalTateHomMapAt Y₀ Y₁ ℓ ((Over.map b).obj U) z) =
      extendRationalTateHomMapAt Y₀ Y₁ ℓ V z :=
    extendRationalTateHomMapAt_congr_point Y₀ Y₁ ℓ t z
  have hC (h : Rational X₀ U ℓ →ₗ[ℚ_[ℓ]] Rational X₁ U ℓ) :
      C h = C₂ (C₁ (C₀ h)) := rfl
  rw [hC, ← hscheme, C₀.apply_symm_apply, hpullback, htest, hz]

section Intermediate

variable (L : IntermediateField F k) [Finite L]

local notation "model" A:max => (baseChange (baseMap F L)).obj A
local notation "testL" => Over.mk (baseMap L k)

private def mappedTestIso : (testL) ≅ (Over.map (baseMap L k)).obj (test) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ baseMap L k) = baseMap L k
    simp)

omit [IsAlgClosure F k] in
private theorem intermediateFieldBaseChangeIso_frobenius :
    ((Φ A) ^ Module.finrank F L).asHom ≫ (intermediateFieldBaseChangeIso L A).hom =
      (intermediateFieldBaseChangeIso L A).hom ≫ (baseChange (baseMap L k)).map
        (fieldFrobenius (model A)).asHom := by
  rw [baseChangedFieldFrobenius_pow_asHom, intermediateFieldBaseChangeIso_naturality,
    baseChange_map_fieldFrobenius_pow]

private theorem finiteModel_genuinePower_intertwiners (hℓ : (ℓ : L) ≠ 0) :
    linearIntertwiners (rationalMap (test) ℓ ((Φ A) ^ Module.finrank F L).asHom)
        (rationalMap (test) ℓ ((Φ B) ^ Module.finrank F L).asHom) ≤
      (extendRationalTateHomMapAt (geom A) (geom B) ℓ (test)).range := by
  let _ : IsAlgClosure L k := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  exact pullbackTate_intertwiners_le_range ℓ (baseMap L k)
    (X₀ := geom A) (X₁ := geom B) (Y₀ := model A) (Y₁ := model B) (U := test) (V := testL)
    (intermediateFieldBaseChangeIso L A) (intermediateFieldBaseChangeIso L B) (mappedTestIso L)
    ((Φ A) ^ Module.finrank F L).asHom ((Φ B) ^ Module.finrank F L).asHom
    (fieldFrobenius (model A)).asHom (fieldFrobenius (model B)).asHom
    (intermediateFieldBaseChangeIso_frobenius A L) (intermediateFieldBaseChangeIso_frobenius B L)
    (hasRationalTateFrobeniusRange_at_algClosure (model A) (model B) ℓ hℓ).ge

end Intermediate

/-- The Tate intertwiners of the same power of genuine Frobenius on two
geometric fibres lie in the scalar-extended geometric Hom image. -/
def HasGenuinePowerTateRange (d : ℕ) : Prop :=
    linearIntertwiners (rationalMap (test) ℓ ((Φ A) ^ d).asHom)
        (rationalMap (test) ℓ ((Φ B) ^ d).asHom) ≤
      (extendRationalTateHomMapAt (geom A) (geom B) ℓ (test)).range

/-- Every Tate intertwiner of a positive genuine Frobenius power comes from a
scalar-extended geometric homomorphism if the prime is invertible. -/
theorem linearIntertwiners_genuinePower_le_range (hℓ : (ℓ : F) ≠ 0) {d : ℕ}
    (hd : 0 < d) :
    HasGenuinePowerTateRange (k := k) A B ℓ d := by
  let _ : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  obtain ⟨L, hL, hdegree⟩ := exists_finiteIntermediateField_finrank (F := F) (Ω := k) hd
  let _ := hL
  have hℓL : (ℓ : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L), map_ne_zero_iff _ (algebraMap F L).injective]
    exact hℓ
  simpa only [HasGenuinePowerTateRange, hdegree] using
    finiteModel_genuinePower_intertwiners A B ℓ L hℓL

end Langlands.AbelianScheme
