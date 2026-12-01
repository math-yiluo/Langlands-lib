import Langlands.Geometry.Building.KPEnlargedBuilding

/-!
# Admissible maps of Bruhat–Tits buildings (KP Definition 14.0.1)

Let `f : G → H` be a homomorphism of connected reductive groups over a nonarchimedean local
field `F`, with building data `B` for `G` and `B'` for `H`. This module defines the
`f`-admissible maps of KP Definition 14.0.1, between the reduced buildings and between the
enlarged buildings.

* `ValuationBuildingData.enlargedTranslation B`: the linear map
  `V(S) → V(S)/V(S)^Φ × CentralFactor G` through which `V(S)` acts by translations on the
  enlarged apartment `Ã(S) = A(S) × CentralFactor G` (KP §4.3.4).
* `ValuationBuildingData.IsChartTorusMap B B' f g h φ`: `f` maps the maximal split torus
  `g S g⁻¹` of `G` into the maximal split torus `h S' h⁻¹` of `H`, through `φ : S → S'`.
* `ValuationBuildingData.IsAdmissibleMap B B' f Φ` and
  `ValuationBuildingData.IsAdmissibleEnlargedMap B B' f Φ`: KP Definition 14.0.1 for maps of
  reduced and of enlarged buildings.
* `ValuationBuildingData.centralFactorMap f`: the map `V(A_G) → V(A_H)` induced by `f`, in the
  coordinates `CentralFactor G = Hom(X^*_F(G), ℝ)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel

namespace Langlands.Geometry.Building.ValuationBuildingData

section Admissible

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-! ### Translations of the enlarged apartment -/

/-- The linear map `V(S) → V(S)/V(S)^Φ × CentralFactor G` by which `V(S)` acts on the enlarged
apartment `Ã(S) = A(S) × CentralFactor G` (KP §4.3.4): the first component is the quotient
map onto the translation space of `A(S)`, the second evaluates the restrictions to `S` of the
rational characters of `G`. -/
def enlargedTranslation (B : ValuationBuildingData G) :
    V B.S →ₗ[ℝ] TranslationSpace B.i × CentralFactor G :=
  LinearMap.prod (rootAnnihilator B.i).mkQ
    ((CentralFactor.dualEquiv G).symm.toLinearMap.comp (BruhatTits.Cartan.restrictionEvaluation B.i))

@[simp] theorem enlargedTranslation_fst (B : ValuationBuildingData G) (v : V B.S) :
    (B.enlargedTranslation v).1 = Submodule.Quotient.mk v :=
  rfl

theorem enlargedTranslation_snd (B : ValuationBuildingData G) (v : V B.S)
    (χ : rationalCharacters G) :
    CentralFactor.dualEquiv G (B.enlargedTranslation v).2 χ =
      eval B.S (BruhatTits.Cartan.characterRestriction B.i χ) v :=
  rfl

/-! ### Maximal split tori in charts -/

/-- `f` maps the maximal split torus `g S g⁻¹` of `G` (the torus of the apartment `g · A(S)`)
into the maximal split torus `h S' h⁻¹` of `H` (the torus of `h · A(S')`), through
`φ : S → S'`: the square `S → G → G → H` (inclusion, conjugation by `g`, `f`) equals
`S → S' → H → H` (`φ`, inclusion, conjugation by `h`). -/
def IsChartTorusMap (B : ValuationBuildingData G) (B' : ValuationBuildingData H) (f : G ⟶ H)
    (g : rationalPoints G) (h : rationalPoints H) (φ : B.S ⟶ B'.S) : Prop :=
  B.i ≫ (G.innerIso g).hom ≫ f = CommGroupScheme.groupHom φ ≫ B'.i ≫ (H.innerIso h).hom

/-! ### Admissible maps -/

/-- KP Definition 14.0.1 for reduced buildings: `Φ : B(G) → B(H)` is `f`-admissible if

1. `Φ(g · y) = f(g) · Φ(y)` for `g ∈ G(F)`, and
2. for every maximal split torus `g S g⁻¹` of `G` there is a maximal split torus `h S' h⁻¹` of
   `H` containing its image under `f` (through `φ : S → S'`) such that `Φ` maps the apartment
   `g · A(S)` into `h · A(S')` and the resulting map `A(S) → A(S')` of chart coordinates is
   equivariant for the map `V(S) → V(S')` induced by `φ`. Here `V(S)` acts on `A(S)` through
   `V(S) → V(S)/V(S)^Φ`. -/
structure IsAdmissibleMap (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    (f : G ⟶ H) (Φ : B.ReducedBuilding → B'.ReducedBuilding) : Prop where
  /-- `Φ` is `f`-equivariant. -/
  map_smul : ∀ (g : rationalPoints G) (y : B.ReducedBuilding),
    Φ (g • y) = rationalPoints.map f g • Φ y
  /-- `Φ` maps apartments into apartments, equivariantly for the induced map of the `V(S)`. -/
  apartment : ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S),
    IsChartTorusMap B B' f g h φ ∧ ∃ a : B.Apartment → B'.Apartment,
      (∀ x, Φ (B.translatedApartmentMap g x) = B'.translatedApartmentMap h (a x)) ∧
      ∀ (v : V B.S) (x : B.Apartment),
        a ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x) =
          (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ a x

/-- KP Definition 14.0.1 for enlarged buildings: `Φ : B̃(G) → B̃(H)` is `f`-admissible if

1. `Φ(g · y) = f(g) · Φ(y)` for `g ∈ G(F)`, and
2. for every maximal split torus `g S g⁻¹` of `G` there is a maximal split torus `h S' h⁻¹` of
   `H` containing its image under `f` (through `φ : S → S'`) such that `Φ` maps the enlarged
   apartment `g · Ã(S)` into `h · Ã(S')` and the resulting map `Ã(S) → Ã(S')` of chart
   coordinates is equivariant for the map `V(S) → V(S')` induced by `φ`. Here `V(S)` acts on
   `Ã(S)` through `enlargedTranslation`. -/
structure IsAdmissibleEnlargedMap (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    (f : G ⟶ H) (Φ : B.EnlargedBuilding → B'.EnlargedBuilding) : Prop where
  /-- `Φ` is `f`-equivariant. -/
  map_smul : ∀ (g : rationalPoints G) (y : B.EnlargedBuilding),
    Φ (g • y) = rationalPoints.map f g • Φ y
  /-- `Φ` maps enlarged apartments into enlarged apartments, equivariantly for the induced
  map of the `V(S)`. -/
  apartment : ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S),
    IsChartTorusMap B B' f g h φ ∧ ∃ a : B.EnlargedApartment → B'.EnlargedApartment,
      (∀ x, Φ (B.enlargedTranslatedApartmentMap g x) =
        B'.enlargedTranslatedApartmentMap h (a x)) ∧
      ∀ (v : V B.S) (x : B.EnlargedApartment),
        a (B.enlargedTranslation v +ᵥ x) = B'.enlargedTranslation (cocharacterMapReal φ v) +ᵥ a x

end Admissible

/-! ### The induced map of central factors -/

section CentralFactorMap

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- The map `V(A_G) → V(A_H)` induced by `f : G → H`, in the coordinates
`CentralFactor G = Hom(X^*_F(G), ℝ)`: precomposition with the pullback of rational characters
`χ ↦ χ ∘ f`. -/
def centralFactorMap (f : G ⟶ H) : CentralFactor G →ₗ[ℝ] CentralFactor H where
  toFun c := (CentralFactor.dualEquiv H).symm
    ((CentralFactor.dualEquiv G c).comp (characterRestrict f))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centralFactorMap_apply (f : G ⟶ H) (c : CentralFactor G) (χ : rationalCharacters H) :
    CentralFactor.dualEquiv H (centralFactorMap f c) χ =
      CentralFactor.dualEquiv G c (characterRestrict f χ) :=
  rfl

end CentralFactorMap

end Langlands.Geometry.Building.ValuationBuildingData
