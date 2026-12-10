import Langlands.Geometry.EtaleProEtaleConstantComparison
import Langlands.Geometry.EtaleInverseImageConstant
import Langlands.Geometry.EtaleGeometricCoefficientPullback
import Langlands.Geometry.EtaleFrobeniusOverBase
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleDerivedSheafCoherence

/-! # Cohomology pullback of constant sheaves and pro-étale cohomology of `C(-, A)`

For an isomorphism of schemes `e : Y' ≅ Y`, the Library's cohomology pullback with coefficients
`Hᵠ(Y_ét, M_Y) ⟶ Hᵠ(Y'_ét, M_{Y'})` along `e` and a coefficient map `ψ : e^* M_Y ⟶ M_{Y'}`
normalized on points of `M` corresponds, under `cohomologyExtIso` and `extToContinuousH`, to the
pullback `continuousSheafHPullback e A q` of the pro-étale cohomology of `C(-, A)`. The canonical
coefficient map `(inverseImageConstantIso e.hom R).hom.app M` is normalized on points.

On the geometric fibre `X̄` of a scheme `X₀` over a finite field, the Frobenius operator on
`Hᵠ(X̄, pr^* G)` for `G ⟶ M_{X₀}` (cohomology pullback along `Φʲ` with the Library's
`frobeniusCoefficient`) becomes, through `constantToContinuousH`, the `j`-th iterate of the
pro-étale pullback along weil-conjectures' geometric Galois Frobenius
(`constantToContinuousH_frobenius`).
-/

noncomputable section

universe u wY wZ wV wR

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Geometry.EtaleConstantFrobeniusComparison

set_option autoImplicit false

open _root_.AlgebraicGeometry AlgebraicGeometry.ProEtale
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleCohomologyExt
  EtaleProEtaleConstantComparison EtaleProEtaleCohomologyComparison EtaleCoefficientUniverseLift
open Langlands.Cohomology.EtaleSmoothProperInertia (unitSheaf)

section Unit

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y) (R : Type u) [CommRing R]

/-- The comparison `R_Z ⟶ g^* R_Y` of constant sheaves is inverse to the Library's
identification of `g^* R_Y` with `R_Z`. -/
theorem unitPullback_comp_inverseImageConstantIso :
    unitPullback g R ≫ (inverseImageConstantIso g R).hom.app (ModuleCat.of R R) = 𝟙 _ := by
  apply ((sectionsAdj Z R).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, unitPullback, Equiv.apply_symm_apply,
    Adjunction.homEquiv_id, Category.assoc]
  exact unit_sectionsPullback_inverseImageConstantIso g R (ModuleCat.of R R)

/-- The Library's identification `g^* M_Y ≅ M_Z` is normalized on points of `M`: it sends the
pullback of the morphism `R_Y ⟶ M_Y` attached to `m : M`, read through `unitPullback`, to the
morphism `R_Z ⟶ M_Z` attached to `m`. -/
theorem unitPullback_comp_constantPoint_inverseImageConstantIso (M : ModuleCat.{u} R) (m : M) :
    unitPullback g R ≫ (inverseImage g R).map (constantPoint Y M m) ≫
        (inverseImageConstantIso g R).hom.app M =
      constantPoint Z M m := by
  have hn := (inverseImageConstantIso g R).hom.naturality
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m))
  dsimp only [Functor.comp_map] at hn
  rw [hn, ← Category.assoc, unitPullback_comp_inverseImageConstantIso, Category.id_comp]

/-- The projection comparison `f^* p^* ≅ q^*` for a commuting triangle `f ≫ p = q`, read on
constant sheaves through `inverseImageConstantIso`, is the comparison `f^* M_Y ≅ M_Z`. -/
theorem projectionInverseImageIso_inverseImageConstantIso {X : Scheme.{u}} (p : Y ⟶ X)
    (q : Z ⟶ X) (e : g ≫ p = q) (M : ModuleCat.{u} R) :
    (projectionInverseImageIso R p q g e).hom.app
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M) ≫
      (inverseImageConstantIso q R).hom.app M =
    (inverseImage g R).map ((inverseImageConstantIso p R).hom.app M) ≫
      (inverseImageConstantIso g R).hom.app M := by
  subst e
  simp only [projectionInverseImageIso, inverseImageCongr_refl, Iso.trans_refl]
  exact inverseImageConstantIso_comp p R g M

/-- **The Frobenius over a base, on constant sheaves.** For `t : Y ⟶ Y` over `p : Y ⟶ X`, the
cohomology pullback along `t` with the projection coefficient on `p^* M_X` corresponds, through
`p^* M_X ≅ M_Y`, to the cohomology pullback along `t` with the coefficient `t^* M_Y ≅ M_Y`. -/
theorem cohomologyPullbackWithCoefficients_projection_inverseImageConstantIso {X : Scheme.{u}}
    (p : Y ⟶ X) (t : Y ⟶ Y) (ht : t ≫ p = p) (M : ModuleCat.{u} R)
    [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    (q : ℕ) :
    cohomologyPullbackWithCoefficients t R q
        ((projectionInverseImageIso R p p t ht).hom.app
          ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M)) ≫
      (cohomology Y R q).map ((inverseImageConstantIso p R).hom.app M) =
    (cohomology Y R q).map ((inverseImageConstantIso p R).hom.app M) ≫
      cohomologyPullbackWithCoefficients t R q ((inverseImageConstantIso t R).hom.app M) := by
  have hn := (cohomologyPullback t R q).naturality ((inverseImageConstantIso p R).hom.app M)
  dsimp only [Functor.comp_map] at hn
  simp only [cohomologyPullbackWithCoefficients, Category.assoc, ← Functor.map_comp]
  rw [projectionInverseImageIso_inverseImageConstantIso t R p p ht M, Functor.map_comp,
    reassoc_of% hn]

/-- Naturality of the cohomology pullback with coefficients along an endomorphism `t` in the
coefficient data: maps of sheaves `β : F₁ ⟶ F₂`, `β' : F₁' ⟶ F₂'` compatible with coefficient
maps `ψᵢ : t^* Fᵢ ⟶ Fᵢ'` intertwine the two cohomology pullbacks. -/
theorem cohomologyPullbackWithCoefficients_naturality (t : Y ⟶ Y)
    [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    (q : ℕ) {F₁ F₂ F₁' F₂' : ModuleSheaf Y R} (ψ₁ : (inverseImage t R).obj F₁ ⟶ F₁')
    (ψ₂ : (inverseImage t R).obj F₂ ⟶ F₂') (β : F₁ ⟶ F₂) (β' : F₁' ⟶ F₂')
    (h : (inverseImage t R).map β ≫ ψ₂ = ψ₁ ≫ β') :
    cohomologyPullbackWithCoefficients t R q ψ₁ ≫ (cohomology Y R q).map β' =
      (cohomology Y R q).map β ≫ cohomologyPullbackWithCoefficients t R q ψ₂ := by
  have hn := (cohomologyPullback t R q).naturality β
  dsimp only [Functor.comp_map] at hn
  simp only [cohomologyPullbackWithCoefficients, Category.assoc, ← Functor.map_comp]
  rw [← h, Functor.map_comp, reassoc_of% hn]

/-- Cohomology pullbacks with the constant coefficient maps `inverseImageConstantIso` compose:
the pullback along `g` followed by the pullback along `g'` is the pullback along `g' ≫ g`. -/
theorem cohomologyPullbackWithCoefficients_inverseImageConstantIso_comp {V : Scheme.{u}}
    (g' : V ⟶ Z) (M : ModuleCat.{u} R)
    [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
    [HasDerivedCategory.{wV} (ModuleSheaf V R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    (q : ℕ) :
    cohomologyPullbackWithCoefficients g R q ((inverseImageConstantIso g R).hom.app M) ≫
        cohomologyPullbackWithCoefficients g' R q ((inverseImageConstantIso g' R).hom.app M) =
      cohomologyPullbackWithCoefficients (g' ≫ g) R q
        ((inverseImageConstantIso (g' ≫ g) R).hom.app M) := by
  have hn := (cohomologyPullback g' R q).naturality ((inverseImageConstantIso g R).hom.app M)
  dsimp only [Functor.comp_map] at hn
  simp only [cohomologyPullbackWithCoefficients, Category.assoc]
  rw [← cohomologyPullback_comp R g g' q, Category.assoc, Category.assoc, ← Functor.map_comp,
    inverseImageConstantIso_comp g R g' M, Functor.map_comp, reassoc_of% hn]

/-- For an automorphism `γ` of `Y`, the cohomology pullback along `γ^(j+1)` with the constant
coefficient map is the `(j+1)`-st iterate of the cohomology pullback along `γ`. -/
theorem cohomologyPullbackWithCoefficients_inverseImageConstantIso_pow (γ : Aut Y)
    (M : ModuleCat.{u} R) [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] (q j : ℕ)
    (y : (cohomology Y R q).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M)) :
    cohomologyPullbackWithCoefficients (γ ^ (j + 1)).asIso.hom R q
        ((inverseImageConstantIso (γ ^ (j + 1)).asIso.hom R).hom.app M) y =
      (cohomologyPullbackWithCoefficients γ.asIso.hom R q
        ((inverseImageConstantIso γ.asIso.hom R).hom.app M))^[j + 1] y := by
  induction j with
  | zero => rw [zero_add, pow_one, Function.iterate_one]
  | succ j ih =>
    rw [pow_succ, Aut.mul_hom, ← cohomologyPullbackWithCoefficients_inverseImageConstantIso_comp,
      ConcreteCategory.comp_apply, ih, Function.iterate_succ_apply' _ (j + 1)]

end Unit

section Continuous

attribute [local instance high] hasExt_moduleSheaf hasExt_sheafEtaleLift hasExt_sheafEtaleAb
  hasExt_sheafProEtAb

variable {R : Type u} [CommRing R] {Y Y' : Scheme.{u}} (M : ModuleCat.{u} R) {A : Type}
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A]
  (ε : M ≃+ A) (e : Y' ≅ Y)

/-- **Cohomology pullback with coefficients of constant sheaves is pro-étale pullback.** For an
isomorphism `e : Y' ≅ Y` and a coefficient map `ψ : e^* M_Y ⟶ M_{Y'}` normalized on points, the
Library's cohomology pullback `Hᵠ(Y_ét, M_Y) ⟶ Hᵠ(Y'_ét, M_{Y'})` along `e` with coefficients `ψ`
corresponds under `cohomologyExtIso` and `extToContinuousH` to `continuousSheafHPullback e A q`. -/
theorem extToContinuousH_cohomologyPullbackWithCoefficients
    [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wZ} (ModuleSheaf Y' R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
    (ψ : (inverseImage e.hom R).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) ⟶
      (constantSheaf Y'.smallEtaleTopology (ModuleCat.{u} R)).obj M)
    (hψ : ∀ m : M, unitPullback e.hom R ≫ (inverseImage e.hom R).map (constantPoint Y M m) ≫ ψ =
        constantPoint Y' M m) (q : ℕ)
    (y : (cohomology Y R q).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M)) :
    extToContinuousH Y' M ε q ((cohomologyExtIso _ q).hom
        (ULift.up (cohomologyPullbackWithCoefficients e.hom R q ψ y))) =
      continuousSheafHPullback e A q
        (extToContinuousH Y M ε q ((cohomologyExtIso _ q).hom (ULift.up y))) := by
  have h1 := ConcreteCategory.congr_hom (cohomologyExtIso_naturality ψ q)
    (ULift.up ((cohomologyPullback e.hom R q).app _ y))
  have h2 : (cohomologyExtIso _ q).hom
      (ULift.up (cohomologyPullbackWithCoefficients e.hom R q ψ y)) =
      ((cohomologyExtIso _ q).hom (ULift.up ((cohomologyPullback e.hom R q).app _ y))).comp
        (Abelian.Ext.mk₀ ψ) (add_zero q) := h1
  rw [h2, cohomologyExtIso_cohomologyPullback]
  exact extToContinuousH_pullback Y M ε e ψ hψ q _

/-- `extToContinuousH_cohomologyPullbackWithCoefficients` for the Library's identification
`e^* M_Y ≅ M_{Y'}` as coefficient map. -/
theorem extToContinuousH_cohomologyPullbackWithCoefficients_inverseImageConstantIso
    [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wZ} (ModuleSheaf Y' R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] (q : ℕ)
    (y : (cohomology Y R q).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M)) :
    extToContinuousH Y' M ε q ((cohomologyExtIso _ q).hom
        (ULift.up (cohomologyPullbackWithCoefficients e.hom R q
          ((inverseImageConstantIso e.hom R).hom.app M) y))) =
      continuousSheafHPullback e A q
        (extToContinuousH Y M ε q ((cohomologyExtIso _ q).hom (ULift.up y))) :=
  extToContinuousH_cohomologyPullbackWithCoefficients M ε e _
    (unitPullback_comp_constantPoint_inverseImageConstantIso e.hom R M) q y

variable (Y) in
/-- The additive map `Hᵠ(Y_ét, M_Y) → Hᵠ(Y_proét, C(-, A))`: `cohomologyExtIso` followed by
`extToContinuousH`. -/
def constantToContinuousH (q : ℕ) :
    (cohomology Y R q).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M) →+
      Sheaf.H (continuousSheaf Y A) q :=
  (extToContinuousH Y M ε q).comp
    ((cohomologyExtIso _ q).hom.hom.comp AddEquiv.ulift.symm.toAddMonoidHom)

theorem constantToContinuousH_apply (q : ℕ)
    (y : (cohomology Y R q).obj ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} R)).obj M)) :
    constantToContinuousH Y M ε q y =
      extToContinuousH Y M ε q ((cohomologyExtIso _ q).hom (ULift.up y)) :=
  rfl

/-- For `Y` quasi-compact and quasi-separated, `constantToContinuousH` is injective (indeed
bijective, by `bijective_extToContinuousH`). -/
theorem injective_constantToContinuousH [CompactSpace Y] [QuasiSeparatedSpace Y] (q : ℕ) :
    Function.Injective (constantToContinuousH Y M ε q) := by
  intro y y' h
  rw [constantToContinuousH_apply, constantToContinuousH_apply] at h
  have h1 := (ConcreteCategory.bijective_of_isIso (cohomologyExtIso _ q).hom).1
    ((bijective_extToContinuousH Y M ε q).1 h)
  exact congrArg ULift.down h1

end Continuous

section GeometricFibre

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open FiniteField Scheme.Hom EtaleFrobeniusCorrespondenceLefschetz

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k))

/-- The `j`-th power of the model Frobenius `Φ₀` of `X₀` is the absolute `|k|ʲ`-power Frobenius. -/
theorem modelFrobenius_pow_eq_iterateFrobenius (j : ℕ) :
    End.asHom (End.of f₀.modelFrobenius ^ j) =
      X₀.iterateFrobenius (ringChar_prime k) (Scheme.isOfCharacteristic_of_hom_spec f₀)
        (frobeniusExponent k * j) := by
  induction j with
  | zero => rw [pow_zero, End.one_asHom, mul_zero, Scheme.iterateFrobenius_zero]
  | succ j ih =>
    rw [pow_succ', End.mul_asHom, ih, Nat.mul_succ, Scheme.iterateFrobenius_add]
    rfl

/-- The `j`-th power `Φʲ` of the scheme Frobenius `Φ = Φ₀ × 𝟙` of the geometric fibre
`X̄ = X₀ ×_k k̄`. -/
abbrev fibreFrobeniusPow (j : ℕ) : f₀.geometricFiber ⟶ f₀.geometricFiber :=
  End.asHom (End.of f₀.geometricFiberFrobenius ^ j)

/-- `Φʲ` lies over the `j`-th power of the model Frobenius. -/
theorem fibreFrobeniusPow_comp_geometricFiberProj (j : ℕ) :
    fibreFrobeniusPow f₀ j ≫ f₀.geometricFiberProj =
      f₀.geometricFiberProj ≫ End.asHom (End.of f₀.modelFrobenius ^ j) := by
  dsimp only [fibreFrobeniusPow]
  induction j with
  | zero => rw [pow_zero, pow_zero, End.one_asHom, End.one_asHom, Category.id_comp,
      Category.comp_id]
  | succ j ih =>
    rw [pow_succ', End.mul_asHom, pow_succ', End.mul_asHom, Category.assoc]
    change _ ≫ f₀.geometricFiberFrobenius ≫ _ = _
    rw [geometricFiberFrobenius_comp_geometricFiberProj, reassoc_of% ih]

/-- `Φʲ` is a morphism over `k̄`. -/
theorem fibreFrobeniusPow_comp_geometricFiberToAlgebraicClosure (j : ℕ) :
    fibreFrobeniusPow f₀ j ≫ f₀.geometricFiberToAlgebraicClosure =
      f₀.geometricFiberToAlgebraicClosure := by
  dsimp only [fibreFrobeniusPow]
  induction j with
  | zero => rw [pow_zero, End.one_asHom, Category.id_comp]
  | succ j ih =>
    rw [pow_succ', End.mul_asHom, Category.assoc]
    change _ ≫ f₀.geometricFiberFrobenius ≫ _ = _
    rw [geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure, ih]

/-- `Φʲ` is the `j`-th power of the geometric Galois Frobenius followed by the absolute
`|k|ʲ`-power Frobenius of the geometric fibre. -/
theorem geometricGaloisFrobenius_pow_hom_comp_iterateFrobenius (j : ℕ) :
    (f₀.geometricGaloisFrobenius ^ j).asIso.hom ≫
        f₀.geometricFiber.iterateFrobenius (ringChar_prime k) f₀.isOfCharacteristic_geometricFiber
          (frobeniusExponent k * j) =
      fibreFrobeniusPow f₀ j := by
  rw [iterateFrobenius_geometricFiber_mul_eq', Iso.hom_inv_id_assoc]

variable (R : Type u) [CommRing R] [HasDerivedCategory.{wY} (ModuleSheaf f₀.geometricFiber R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- **The Frobenius operator on the geometric fibre is the Galois pullback.** The cohomology
pullback along `Φʲ` with the Library's Frobenius coefficient `frobeniusCoefficient` is the
cohomology pullback along the `j`-th power of the geometric Galois Frobenius with the projection
coefficient. This is the Library's `cohomologyPullbackWithCoefficients_frobeniusFromBase`. -/
theorem cohomologyPullbackWithCoefficients_frobeniusCoefficient (j : ℕ) (G : ModuleSheaf X₀ R)
    (q : ℕ) :
    cohomologyPullbackWithCoefficients (fibreFrobeniusPow f₀ j) R q
        ((frobeniusCoefficient (𝒪 := R) f₀ f₀.geometricFiberProj (fibreFrobeniusPow f₀ j) j
          (fibreFrobeniusPow_comp_geometricFiberProj f₀ j)).app G) =
      cohomologyPullbackWithCoefficients (f₀.geometricGaloisFrobenius ^ j).asIso.hom R q
        ((projectionInverseImageIso R f₀.geometricFiberProj f₀.geometricFiberProj _
          (geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj f₀ j)).hom.app G) :=
  EtaleAbsoluteFrobenius.cohomologyPullbackWithCoefficients_frobeniusFromBase
    f₀.geometricFiberProj (ringChar_prime k) (Scheme.isOfCharacteristic_of_hom_spec f₀)
    (frobeniusExponent k * j) (fibreFrobeniusPow f₀ j)
    f₀.isOfCharacteristic_geometricFiber _
    (geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj f₀ j)
    ((fibreFrobeniusPow_comp_geometricFiberProj f₀ j).trans
      (congrArg (fun t => f₀.geometricFiberProj ≫ t) (modelFrobenius_pow_eq_iterateFrobenius f₀ j)))
    (geometricGaloisFrobenius_pow_hom_comp_iterateFrobenius f₀ j) G q

end GeometricFibre

section FrobeniusLevel

open FiniteField Scheme.Hom EtaleFrobeniusCorrespondenceLefschetz

variable {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Spec (.of k))
  {R : Type u} [CommRing R] [HasDerivedCategory.{wY} (ModuleSheaf f₀.geometricFiber R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

/-- **The Frobenius operator on constant coefficients.** For a sheaf `G` on `X₀` with a map
`α : G ⟶ M_{X₀}`, the comparison `β : pr^* G ⟶ pr^* M_{X₀} ≅ M_{X̄}` intertwines the Frobenius
operator on `Hᵠ(X̄, pr^* G)` with the cohomology pullback along the `j`-th power of the geometric
Galois Frobenius with the coefficient `g^* M_{X̄} ≅ M_{X̄}`. -/
theorem frobeniusCoefficient_comp_cohomology_map (j q : ℕ) (G : ModuleSheaf X₀ R)
    (α : G ⟶ (constantSheaf X₀.smallEtaleTopology (ModuleCat.{u} R)).obj M) :
    cohomologyPullbackWithCoefficients (fibreFrobeniusPow f₀ j) R q
        ((frobeniusCoefficient (𝒪 := R) f₀ f₀.geometricFiberProj (fibreFrobeniusPow f₀ j) j
          (fibreFrobeniusPow_comp_geometricFiberProj f₀ j)).app G) ≫
      (cohomology f₀.geometricFiber R q).map ((inverseImage f₀.geometricFiberProj R).map α ≫
        (inverseImageConstantIso f₀.geometricFiberProj R).hom.app M) =
    (cohomology f₀.geometricFiber R q).map ((inverseImage f₀.geometricFiberProj R).map α ≫
        (inverseImageConstantIso f₀.geometricFiberProj R).hom.app M) ≫
      cohomologyPullbackWithCoefficients (f₀.geometricGaloisFrobenius ^ j).asIso.hom R q
        ((inverseImageConstantIso (f₀.geometricGaloisFrobenius ^ j).asIso.hom R).hom.app M) := by
  have hn := (projectionInverseImageIso R f₀.geometricFiberProj f₀.geometricFiberProj _
    (geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj f₀ j)).hom.naturality α
  rw [Functor.comp_map] at hn
  rw [cohomologyPullbackWithCoefficients_frobeniusCoefficient, Functor.map_comp,
    reassoc_of% (cohomologyPullbackWithCoefficients_naturality R _ q _ _ _ _ hn),
    cohomologyPullbackWithCoefficients_projection_inverseImageConstantIso, Category.assoc]

section Continuous

attribute [local instance high] hasExt_moduleSheaf hasExt_sheafEtaleLift hasExt_sheafEtaleAb
  hasExt_sheafProEtAb

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [IsTopologicalAddGroup A] (ε : M ≃+ A)

/-- **The Frobenius operator in pro-étale cohomology.** Through `β : pr^* G ⟶ M_{X̄}` and
`constantToContinuousH`, the Frobenius operator on `Hᵠ(X̄, pr^* G)` for `j > 0` becomes the
`j`-th iterate of the pullback `continuousSheafHPullback` along the geometric Galois Frobenius on
`Hᵠ(X̄_proét, C(-, A))`. -/
theorem constantToContinuousH_frobenius (j q : ℕ) (hj : 0 < j) (G : ModuleSheaf X₀ R)
    (α : G ⟶ (constantSheaf X₀.smallEtaleTopology (ModuleCat.{u} R)).obj M)
    (y : (cohomology f₀.geometricFiber R q).obj ((inverseImage f₀.geometricFiberProj R).obj G)) :
    constantToContinuousH f₀.geometricFiber M ε q
        ((cohomology f₀.geometricFiber R q).map ((inverseImage f₀.geometricFiberProj R).map α ≫
          (inverseImageConstantIso f₀.geometricFiberProj R).hom.app M)
          (cohomologyPullbackWithCoefficients (fibreFrobeniusPow f₀ j) R q
            ((frobeniusCoefficient (𝒪 := R) f₀ f₀.geometricFiberProj (fibreFrobeniusPow f₀ j) j
              (fibreFrobeniusPow_comp_geometricFiberProj f₀ j)).app G) y)) =
      (continuousSheafHPullback f₀.geometricGaloisFrobenius.asIso A q)^[j]
        (constantToContinuousH f₀.geometricFiber M ε q
          ((cohomology f₀.geometricFiber R q).map ((inverseImage f₀.geometricFiberProj R).map α ≫
            (inverseImageConstantIso f₀.geometricFiberProj R).hom.app M) y)) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [← ConcreteCategory.comp_apply, frobeniusCoefficient_comp_cohomology_map,
    ConcreteCategory.comp_apply, cohomologyPullbackWithCoefficients_inverseImageConstantIso_pow]
  refine Function.Semiconj.iterate_right (f := constantToContinuousH f₀.geometricFiber M ε q)
    (fun z => ?_) (j + 1) _
  rw [constantToContinuousH_apply, constantToContinuousH_apply]
  exact extToContinuousH_cohomologyPullbackWithCoefficients_inverseImageConstantIso M ε
    f₀.geometricGaloisFrobenius.asIso q z

end Continuous

end FrobeniusLevel

end Langlands.Geometry.EtaleConstantFrobeniusComparison
