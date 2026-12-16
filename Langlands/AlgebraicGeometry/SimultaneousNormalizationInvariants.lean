import Langlands.AlgebraicGeometry.SimultaneousNormalization
import Langlands.AlgebraicGeometry.Modules.DerivedRestriction
import Langlands.AlgebraicGeometry.Modules.PushforwardBaseChangeOf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Connected.Clopen

/-!
# Local constancy of the invariants of a simultaneous normalization

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 5.1.2, printed p. 91.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- The structure morphism `𝒪_Y ⟶ ξ_* 𝒪_Z` of `𝒪_Y`-modules given by `ξ : Z ⟶ Y`. -/
def structureToPushforward {Y Z : Scheme.{u}} (ξ : Z ⟶ Y) :
    SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward ξ).obj (SheafOfModules.unit Z.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit ξ.toRingCatSheafHom

/-- The `𝒪_Y`-module `ξ_* 𝒪_Z / 𝒪_Y`: the cokernel of `structureToPushforward ξ` in the abelian
category of `𝒪_Y`-modules. -/
def normalizationQuotient {Y Z : Scheme.{u}} (ξ : Z ⟶ Y) : Y.Modules :=
  cokernel (structureToPushforward ξ)

/-- The projection `ξ_* 𝒪_Z ⟶ ξ_* 𝒪_Z / 𝒪_Y`. -/
def normalizationQuotientπ {Y Z : Scheme.{u}} (ξ : Z ⟶ Y) :
    (Scheme.Modules.pushforward ξ).obj (SheafOfModules.unit Z.ringCatSheaf) ⟶
      normalizationQuotient ξ :=
  cokernel.π (structureToPushforward ξ)

/-- The square formed by `ξ`, its base change `ξ_T` and the two first projections commutes. -/
theorem fst_comp_eq_normalizationBaseChange_comp_fst {Y Z S T : Scheme.{u}} (y : Y ⟶ S)
    (ξ : Z ⟶ Y) (t : T ⟶ S) :
    pullback.fst (ξ ≫ y) t ≫ ξ = normalizationBaseChange y ξ t ≫ pullback.fst y t := by
  simp [normalizationBaseChange]

/-- The base change morphism `t'^* ξ_* 𝒪_Z ⟶ ξ_{T*} 𝒪_{Z_T}` for the base change
`ξ_T : Z_T ⟶ Y_T` of `ξ` along `t : T ⟶ S`, where `t' : Y_T ⟶ Y` and `t'' : Z_T ⟶ Z` are the
projections: the adjunct of `ξ_*` applied to the structure morphism `𝒪_Z ⟶ t''_* 𝒪_{Z_T}`. -/
def structurePushforwardBaseChange {Y Z S T : Scheme.{u}} (y : Y ⟶ S) (ξ : Z ⟶ Y)
    (t : T ⟶ S) :
    (Scheme.Modules.pullback (pullback.fst y t)).obj
        ((Scheme.Modules.pushforward ξ).obj (SheafOfModules.unit Z.ringCatSheaf)) ⟶
      (Scheme.Modules.pushforward (normalizationBaseChange y ξ t)).obj
        (SheafOfModules.unit (pullback (ξ ≫ y) t).ringCatSheaf) :=
  Modules.DerivedSections.pushforwardBaseChangeOf ξ (pullback.fst y t)
    (normalizationBaseChange y ξ t) (pullback.fst (ξ ≫ y) t)
    (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t)
    (structureToPushforward (pullback.fst (ξ ≫ y) t))

/-- Ngô 5.1.2 (1), with compatibility with base change. For a simultaneous normalization
`ξ : Z ⟶ Y` of a projective flat family `y : Y ⟶ S` of reduced curves, the direct image
`y_* Q` of `Q = ξ_* 𝒪_Z / 𝒪_Y` is a locally free `𝒪_S`-module of finite type. Its formation
commutes with every base change `t : T ⟶ S`: the base change morphism `t^* y_* Q ⟶ y_{T*} t'^* Q`
is an isomorphism, and there is an isomorphism `t'^* Q ≅ ξ_{T*} 𝒪_{Z_T} / 𝒪_{Y_T}` with the
quotient of the base changed normalization which is compatible with the projections from
`t'^* ξ_* 𝒪_Z` and `ξ_{T*} 𝒪_{Z_T}` and the base change morphism between them. -/
def NormalizationQuotientDirectImageStatement : Prop :=
  ∀ (S Y Z : Scheme.{u}) (y : Y ⟶ S) (ξ : Z ⟶ Y),
    IsReducedCurveFamily y → IsSimultaneousNormalization y ξ →
    SheafOfModules.IsLocallyFree
        ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)) ∧
      SheafOfModules.IsFiniteType
        ((Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)) ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ S),
        IsIso (Modules.DerivedSections.pushforwardBaseChange t y (pullback.snd y t)
            (pullback.fst y t) pullback.condition (normalizationQuotient ξ)) ∧
          ∃ e : (Scheme.Modules.pullback (pullback.fst y t)).obj (normalizationQuotient ξ) ≅
              normalizationQuotient (normalizationBaseChange y ξ t),
            (Scheme.Modules.pullback (pullback.fst y t)).map (normalizationQuotientπ ξ) ≫ e.hom =
              structurePushforwardBaseChange y ξ t ≫
                normalizationQuotientπ (normalizationBaseChange y ξ t)

/-- Ngô 5.1.2 (2). For a simultaneous normalization `ξ : Z ⟶ Y` of a projective flat family
`y : Y ⟶ S` of reduced curves, the connected components of the geometric fibres of `ξ ≫ y` form a
finite étale `S`-scheme: there are a finite étale `e : S' ⟶ S` and `g : Z ⟶ S'` with
`g ≫ e = ξ ≫ y` such that, over every geometric point `s` of `S`, the base change of `g` is
surjective and two points of the geometric fibre of `ξ ≫ y` have the same image exactly when they
lie in the same connected component. -/
def NormalizationComponentsStatement : Prop :=
  ∀ (S Y Z : Scheme.{u}) (y : Y ⟶ S) (ξ : Z ⟶ Y),
    IsReducedCurveFamily y → IsSimultaneousNormalization y ξ →
    ∃ (S' : Scheme.{u}) (e : S' ⟶ S) (g : Z ⟶ S') (hge : g ≫ e = ξ ≫ y),
      IsFinite e ∧ Etale e ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S),
        let gs : pullback (ξ ≫ y) s ⟶ pullback e s :=
          pullback.map (ξ ≫ y) s e s g (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hge])
            (by rw [Category.comp_id, Category.id_comp])
        Function.Surjective gs ∧
          ∀ x x' : ↥(pullback (ξ ≫ y) s),
            gs x = gs x' ↔ connectedComponent x = connectedComponent x'

end Langlands.AlgebraicGeometry
