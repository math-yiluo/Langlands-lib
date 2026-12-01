import Langlands.Geometry.Building.Admissible.Maps

/-!
# Adapted pairs of points (KP Definition 14.5.1 and Remark 14.5.2)

Let `f : G ⟶ H` be a homomorphism (in the applications a closed immersion of connected reductive
groups) over a nonarchimedean local field `F`, with building data `B` for `G` and `B'` for `H`,
and let `a_G : A ⟶ G` be a torus (in the applications the split component `A_G` of `G`). This
module defines, in the apartment charts `g · Ã(S)` of the Library's buildings:

* `ValuationBuildingData.enlargedTorusLocus B' j`: the union of the enlarged apartments of `H`
  whose maximal split torus contains the image of `j : A ⟶ H` (KP's `B̃(H)_A` for split `A`);
* `ValuationBuildingData.enlargedChartTranslate B' h φ y₀ v`: the translate of the point
  `h · y₀` by `v ∈ V(T)`, acting through `φ : T ⟶ S'` in the apartment `h · Ã(S')`;
* `ValuationBuildingData.IsAdaptedChart B B' f g x₀ h φ y₀`: the three conditions of KP
  Definition 14.5.1, in the enlarged form of Remark 14.5.2, for the maximal split torus
  `g S g⁻¹` of `G` and the point `h · y₀` of an apartment of `H` containing it;
* `ValuationBuildingData.IsAdaptedPair B B' f a_G x̃ ỹ`: the pair `(x̃, ỹ)` is adapted;
* `ValuationBuildingData.IsNormalizerApartmentEmbedding B B' f Φ`: `Φ : A(S) → B(H)` is an
  injective `V(S) ⋊ N_G(S)(F)`-equivariant map of the apartment of `S` into an apartment of `H`
  containing `S` (the embeddings of KP Proposition 14.4.1, with `M = Z_H(A_G)` in the role of
  `H`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-! ### Loci of apartments containing a torus -/

/-- The union of the enlarged apartments `h · Ã(S')` of `H` whose maximal split torus
`h S' h⁻¹` contains the image of `j : A ⟶ H`, that is, through which `j` factors. For a split
torus `A` this is KP's `B̃(H)_A` (KP Proposition 9.3.11 and §14.4: the union of the apartments of
the maximal split tori containing `A`). -/
def enlargedTorusLocus (B' : ValuationBuildingData H)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ H) :
    Set B'.EnlargedBuilding :=
  {y | ∃ (h : rationalPoints H) (ψ : A ⟶ B'.S),
    j = CommGroupScheme.groupHom ψ ≫ B'.i ≫ (H.innerIso h).hom ∧
      y ∈ B'.enlargedTranslatedApartment h}

/-- The union of the apartments `h · A(S')` of `H` whose maximal split torus `h S' h⁻¹`
contains the image of `j : A ⟶ H`. For a split torus `A` this is KP's `B(H)_A` (KP
Proposition 9.3.11 and §14.4). -/
def torusLocus (B' : ValuationBuildingData H)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (j : A.toGrp ⟶ H) :
    Set B'.ReducedBuilding :=
  {y | ∃ (h : rationalPoints H) (ψ : A ⟶ B'.S),
    j = CommGroupScheme.groupHom ψ ≫ B'.i ≫ (H.innerIso h).hom ∧
      y ∈ Set.range (B'.translatedApartmentMap h)}

/-! ### Translations in a chart -/

/-- The point `h · (φ_* v + y₀)` of `B̃(H)`: the translate of `h · y₀` by `v ∈ V(T)`, where
`V(T)` acts on the enlarged apartment `h · Ã(S')` through `φ : T ⟶ S'`. -/
def enlargedChartTranslate (B' : ValuationBuildingData H)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (h : rationalPoints H) (φ : T ⟶ B'.S)
    (y₀ : B'.EnlargedApartment) (v : V T) : B'.EnlargedBuilding :=
  B'.enlargedTranslatedApartmentMap h (B'.enlargedTranslation (cocharacterMapReal φ v) +ᵥ y₀)

/-- The point `h · (φ_* v + y₀)` of `B(H)`: the translate of `h · y₀` by `v ∈ V(T)`, where
`V(T)` acts on the apartment `h · A(S')` through `φ : T ⟶ S'` and `V(S') → V(S')/V(S')^Φ`. -/
def chartTranslate (B' : ValuationBuildingData H)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (h : rationalPoints H) (φ : T ⟶ B'.S)
    (y₀ : B'.Apartment) (v : V T) : B'.ReducedBuilding :=
  B'.translatedApartmentMap h
    ((Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ y₀)

/-! ### Adapted pairs -/

/-- The conditions of KP Definition 14.5.1, in the enlarged form of Remark 14.5.2, for the
maximal split torus `g S g⁻¹` of `G` (whose enlarged apartment `g · Ã(S)` contains
`x̃ = g · x₀`) and the point `ỹ = h · y₀` of the enlarged apartment `h · Ã(S')` of `H`, where
`f` maps `g S g⁻¹` into `h S' h⁻¹` through `φ` (so `ỹ ∈ B̃(H)_{g S g⁻¹}`). Writing `ỹ + v` for
`enlargedChartTranslate B' h φ y₀ v` and `n' = g n g⁻¹` for the element of `N_G(g S g⁻¹)(F)`
corresponding to `n ∈ N_G(S)(F)`:

1. the `V(S)`-orbit of `ỹ` is `N_G(S)(F)`-stable: `f(n') · ỹ = ỹ + u` for some `u ∈ V(S)`;
2. the `V(S)`-equivariant map `x̃ + v ↦ ỹ + v` is `N_G(S)(F)`-equivariant; equivalently, its
   projection to `B(M)`, `M = Z_H(A_G)`, is the embedding `φ_{S, ȳ}` of KP Proposition 14.4.1,
   so that `φ_{S, ȳ}` maps the reduced image of `x̃` to the image `y_M` of `ỹ` in `B(M)`;
3. `G(F)_{x̃ + v} ⊆ f⁻¹(H(F)_{ỹ + v})` for every `v ∈ V(S)`, with full stabilizers of points of
   the enlarged buildings. -/
structure IsAdaptedChart (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    (f : G ⟶ H) (g : rationalPoints G) (x₀ : B.EnlargedApartment) (h : rationalPoints H)
    (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment) : Prop where
  /-- `f` maps the maximal split torus `g S g⁻¹` into `h S' h⁻¹`, through `φ`. -/
  isChartTorusMap : IsChartTorusMap B B' f g h φ
  /-- Condition (1): the image of `ỹ` in `B̃(H)_S / V(S)` is fixed by `N_G(S)(F)`. -/
  normalizer_orbit : ∀ n : normalizerPoints B.i, ∃ u : V B.S,
    rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
        B'.enlargedTranslatedApartmentMap h y₀ =
      B'.enlargedChartTranslate h φ y₀ u
  /-- Condition (2): the map `x̃ + v ↦ ỹ + v` is `N_G(S)(F)`-equivariant. -/
  normalizer_equivariant : ∀ (n : normalizerPoints B.i) (v w : V B.S),
    n • (B.enlargedTranslation v +ᵥ x₀) = B.enlargedTranslation w +ᵥ x₀ →
      rationalPoints.map f (g * (n : rationalPoints G) * g⁻¹) •
          B'.enlargedChartTranslate h φ y₀ v =
        B'.enlargedChartTranslate h φ y₀ w
  /-- Condition (3): `G(F)_{x̃ + v} ⊆ H(F)_{ỹ + v}` for every `v ∈ V(S)`. -/
  stabilizer_le : ∀ v : V B.S,
    B.enlargedStabilizer
        (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation v +ᵥ x₀)) ≤
      (B'.enlargedStabilizer (B'.enlargedChartTranslate h φ y₀ v)).comap
        (rationalPoints.map f)

/-- KP Definition 14.5.1 with Remark 14.5.2: the pair `(x̃, ỹ) ∈ B̃(G) × B̃(H)` is adapted
(for `f : G ⟶ H` and the split component `a_G : A ⟶ G`) if

* `ỹ ∈ B̃(H)_{A_G}`, and
* for every maximal split torus `g S g⁻¹` of `G` whose enlarged apartment contains `x̃`, say
  `x̃ = g · x₀`, there is an enlarged apartment `h · Ã(S')` of `H` containing `ỹ = h · y₀` whose
  torus contains `f(g S g⁻¹)` (through `φ`), such that the three conditions of
  `IsAdaptedChart` hold. -/
structure IsAdaptedPair (B : ValuationBuildingData G) (B' : ValuationBuildingData H)
    (f : G ⟶ H) {A : CommGroupScheme (Spec (CommRingCat.of F))} (aG : A.toGrp ⟶ G)
    (x : B.EnlargedBuilding) (y : B'.EnlargedBuilding) : Prop where
  /-- `ỹ ∈ B̃(H)_{A_G}`. -/
  mem_enlargedTorusLocus : y ∈ B'.enlargedTorusLocus (aG ≫ f)
  /-- Conditions (1)–(3) for every maximal split torus whose apartment contains `x̃`. -/
  isAdaptedChart : ∀ (g : rationalPoints G) (x₀ : B.EnlargedApartment),
    B.enlargedTranslatedApartmentMap g x₀ = x →
      ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S) (y₀ : B'.EnlargedApartment),
        B'.enlargedTranslatedApartmentMap h y₀ = y ∧ IsAdaptedChart B B' f g x₀ h φ y₀

/-! ### Equivariant embeddings of an apartment -/

/-- `Φ : A(S) → B(H)` is a `V(S) ⋊ N_G(S)(F)`-equivariant embedding of the apartment of `S`
(KP §14.4, before Proposition 14.4.1, with `H` in the role of `M` and `f` the closed immersion
`G ⟶ M`): there is an apartment `h · A(S')` of `H` whose torus contains `f(S)` (through `φ`)
such that `Φ = h · a` for a map `a : A(S) → A(S')` that is equivariant for `V(S) → V(S')`,
`Φ(n · z) = f(n) · Φ(z)` for `n ∈ N_G(S)(F)`, and `Φ` is injective. -/
structure IsNormalizerApartmentEmbedding (B : ValuationBuildingData G)
    (B' : ValuationBuildingData H) (f : G ⟶ H) (Φ : B.Apartment → B'.ReducedBuilding) :
    Prop where
  /-- `Φ` maps `A(S)` into an apartment of `H` containing `f(S)`, equivariantly for `V(S)`. -/
  apartment : ∃ (h : rationalPoints H) (φ : B.S ⟶ B'.S),
    IsChartTorusMap B B' f 1 h φ ∧ ∃ a : B.Apartment → B'.Apartment,
      (∀ z, Φ z = B'.translatedApartmentMap h (a z)) ∧
      ∀ (v : V B.S) (z : B.Apartment),
        a ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ z) =
          (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ a z
  /-- `Φ` is `N_G(S)(F)`-equivariant. -/
  map_smul : ∀ (n : normalizerPoints B.i) (z : B.Apartment),
    Φ (n • z) = rationalPoints.map f (n : rationalPoints G) • Φ z
  /-- `Φ` is injective. -/
  injective : Function.Injective Φ

end Langlands.Geometry.Building.ValuationBuildingData
