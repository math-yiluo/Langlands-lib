import Langlands.Geometry.Building.FullValidity.Assignment
import Langlands.LocalField.FiniteExtension
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-!
# The Galois action on the building of a base change (KP Axiom 4.1.17 and §9.2.1)

Let `F` be a nonarchimedean local field, `l/F` a finite Galois extension whose valuation
extends that of `F`, and `G` a connected reductive group over `F`. In a KP building assignment
`𝔅`, the Galois group `Gal(l/F)` acts on the reduced building `B(G_l)` that `𝔅` assigns to
`G_l` over `l`, by isomorphisms of buildings that are semilinear for the action of `Gal(l/F)`
on `G(l)` (KP Axiom 4.1.17 applied to the elements of `Gal(l/F)`, as in KP §9.2.1 and §12.9).

* `IsValuationExtension F l`: the valuation of `l` restricts to that of `F`.
* `FiniteExtensionLocalFieldAgreementStatement`: such a local-field structure on a finite
  extension `l` is the spectral structure of `Langlands.LocalField.FiniteExtension`.
* `KPBuildingAssignment.baseChangeBuildingData`, `baseChangeBuilding`: the building data and
  reduced building of `G_l` in `𝔅`.
* `KPBuildingAssignment.IsGaloisBuildingAction`: a group homomorphism
  `ρ : Gal(l/F) → Perm B(G_l)` whose values are isomorphisms of buildings with
  `ρ(σ)(g · y) = σ(g) · ρ(σ)(y)`.
* `EquivariantBuildingAutomorphismStatement`: in a valid assignment, the only isomorphism of
  buildings `B(G) → B(G)` with `Φ(g · y) = g · Φ(y)` is the identity (KP Corollary 4.2.21,
  extended from isometries to isomorphisms of buildings; compare Lemma 14.0.5).
* `GaloisBuildingActionStatement`: in a valid assignment such an action exists.
* `GaloisBuildingActionUniquenessStatement`: in a valid assignment there is at most one such
  action.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

/-- The valuation of `l` extends that of `F`: the valuative relation of `l` restricts along
`F → l` to the valuative relation of `F`. For a finite extension of a nonarchimedean local field
this determines the valuation of `l` (the unique extension of the valuation of `F`). -/
def IsValuationExtension (F l : Type u) [Field F] [ValuativeRel F] [Field l] [ValuativeRel l]
    [Algebra F l] : Prop :=
  ∀ x y : F, algebraMap F l x ≤ᵥ algebraMap F l y ↔ x ≤ᵥ y

/-- **The local-field structure of a finite extension (uniqueness of the extended valuation).**
Let `F` be a nonarchimedean local field and `l/F` a finite extension. Every structure of
nonarchimedean local field on `l` whose valuation extends that of `F` is the spectral structure
of `Langlands.LocalField.FiniteExtension`: its valuative relation is
`LocalField.FiniteExtension.valuativeRel F l` and its topology is that of the spectral norm
`LocalField.FiniteExtension.normedField F l`. -/
def FiniteExtensionLocalFieldAgreementStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (l : Type u) [Field l] [Algebra F l] [FiniteDimensional F l]
    (vl : ValuativeRel l) (tl : TopologicalSpace l), IsNonarchimedeanLocalField l →
      IsValuationExtension F l →
        vl = LocalField.FiniteExtension.valuativeRel F l ∧
          tl = (LocalField.FiniteExtension.normedField F l).toNormedField.toUniformSpace.toTopologicalSpace

/-- `G_l` is connected reductive (`connectedReductiveFieldExtensionStatement`). -/
theorem isConnectedReductive_baseChanged (F l : Type u) [Field F] [Field l] [Algebra F l]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G) :
    IsConnectedReductive (baseChanged F l G) :=
  connectedReductiveFieldExtensionStatement F l G hG

/-- The base change of an affine group scheme is affine. -/
instance isAffineHom_baseChanged (F l : Type u) [Field F] [Field l] [Algebra F l]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F l G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F l))
  infer_instance

namespace KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u})
  (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  [Algebra F l]
  (G : GroupScheme (Spec (CommRingCat.of F)))

variable [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)

/-- The building data that `𝔅` assigns to `G_l` over `l`. -/
abbrev baseChangeBuildingData : ValuationBuildingData (baseChanged F l G) :=
  𝔅.buildingData l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)

/-- The reduced building `B(G_l)` that `𝔅` assigns to `G_l` over `l`. -/
abbrev baseChangeBuilding : Type u :=
  𝔅.building l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)

/-- An action of `Gal(l/F)` on `B(G_l)` in the sense of KP Axiom 4.1.17 and §9.2.1: a group
homomorphism `ρ : Gal(l/F) → Perm B(G_l)` such that every `ρ(σ)` is an isomorphism of buildings
(`ValuationBuildingData.IsBuildingIso`) and `ρ(σ)(g · y) = σ(g) · ρ(σ)(y)` for `g ∈ G(l)` and
`y ∈ B(G_l)`, where `σ(g)` is the Galois conjugate `rationalConjugate F l G σ g`. -/
def IsGaloisBuildingAction
    (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)) : Prop :=
  ∀ σ : l ≃ₐ[F] l,
    ValuationBuildingData.IsBuildingIso (𝔅.baseChangeBuildingData F l G hG)
        (𝔅.baseChangeBuildingData F l G hG) (ρ σ) ∧
      ∀ (g : rationalPoints (baseChanged F l G)) (y : 𝔅.baseChangeBuilding F l G hG),
        ρ σ (g • y) = rationalConjugate F l G σ g • ρ σ y

end KPBuildingAssignment

/-- **Rigidity of the building (KP Corollary 4.2.21 for isomorphisms of buildings).** In a valid
KP building assignment `𝔅`, let `G` be a connected reductive group over a nonarchimedean local
field `F`. Every isomorphism of buildings `Φ : B(G) → B(G)` with `Φ(g · y) = g · Φ(y)` for all
`g ∈ G(F)` is the identity. KP states this for isometries; the paired Markdown explains the
extension to maps that are affine on apartments. -/
def EquivariantBuildingAutomorphismStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G) (Φ : 𝔅.building F G hG ≃ 𝔅.building F G hG),
      ValuationBuildingData.IsEquivariantBuildingIso (𝔅.buildingData F G hG)
          (𝔅.buildingData F G hG) (MonoidHom.id _) Φ →
        Φ = Equiv.refl _

/-- **The Galois action on `B(G_l)` (KP Axiom 4.1.17, §9.2.1 and §12.9).** In a valid KP
building assignment `𝔅`, let `F` be a nonarchimedean local field, `l/F` a finite Galois
extension whose valuation extends that of `F`, and `G` a connected reductive group over `F`.
Then there is a group homomorphism `ρ : Gal(l/F) → Perm B(G_l)` whose values are isomorphisms of
buildings with `ρ(σ)(g · y) = σ(g) · ρ(σ)(y)` for `g ∈ G(l)` and `y ∈ B(G_l)`. -/
def GaloisBuildingActionStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G),
        ∃ ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG),
          𝔅.IsGaloisBuildingAction F l G hG ρ

/-- **Uniqueness of the Galois action on `B(G_l)`.** In a valid KP building assignment `𝔅`, let
`F` be a nonarchimedean local field, `l/F` a finite Galois extension whose valuation extends that
of `F`, and `G` a connected reductive group over `F`. Two actions of `Gal(l/F)` on `B(G_l)` by
isomorphisms of buildings with `ρ(σ)(g · y) = σ(g) · ρ(σ)(y)` are equal. -/
def GaloisBuildingActionUniquenessStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ ρ' : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ → 𝔅.IsGaloisBuildingAction F l G hG ρ' → ρ = ρ'

end Langlands.Geometry.Building
