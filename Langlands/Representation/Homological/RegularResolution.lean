import Langlands.Representation.Category.Abelian
import Langlands.CategoryTheory.RenardFiniteType
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Dynamic.AffineRepresentability
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution

/-! # Finite projective models for regular duality -/

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidAlgebra
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

universe u v

namespace Langlands.SmoothRep

/-- Projective resolutions are written as injective resolutions in the opposite
category so that applying a contravariant Hom gives a cochain complex directly. -/
def HasFiniteProjectiveModel {H : Type u} [Group H] [TopologicalSpace H]
    (X : SmoothRep.{0,u,v} ℂ H) : Prop :=
  ∃ (I : InjectiveResolution (op X)) (d : ℕ),
    (∀ n, Module.Finite ℂ[H] (I.cocomplex.X n).unop.representation.asModule) ∧
    ∀ n, d < n → Limits.IsZero (I.cocomplex.X n)

/-- Conversion of a finite dimension bound to a model with finite-type terms
in a Noetherian smooth category. -/
def FiniteProjectiveModelOfDimensionStatement : Prop :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H],
    Renard.IsNoetherianCategory (SmoothRep.{0,u,max u v} ℂ H) →
    ∀ (X : SmoothRep.{0,u,max u v} ℂ H), Module.Finite ℂ[H] X.representation.asModule →
    ∀ d : ℕ, HasProjectiveDimensionLE X d → HasFiniteProjectiveModel X

/-- Finite projective dimension of the smooth category of rational points,
without specifying an optimal bound. -/
def RationalProjectiveDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (RationalPoint k G.X) := rationalPointTopology k G.X
    ∃ d : ℕ, ∀ X : SmoothRep.{0,u,max u v} ℂ (RationalPoint k G.X),
      HasProjectiveDimensionLE X d

/-- Finite-length objects on the actual group and each dynamic Levi admit
bounded resolutions by finitely generated ambient projectives. -/
def RationalFiniteProjectiveModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (RationalPoint k G.X) := rationalPointTopology k G.X
    (∀ X : SmoothRep.{0,u,max u v} ℂ (RationalPoint k G.X),
      X.HasFiniteLength → HasFiniteProjectiveModel X) ∧
    ∀ (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
      (X : SmoothRep.{0,u,max u v} ℂ ((Dynamic.centralizer χ).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))) : Subgroup (RationalPoint k G.X))),
      X.HasFiniteLength → HasFiniteProjectiveModel X

end Langlands.SmoothRep
