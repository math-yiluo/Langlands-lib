import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData

/-!
# Extension of scalars over the maximal unramified extension (KP 7.9.2, Galois case)

Let `K` be the maximal unramified extension of a nonarchimedean local field `F` (the Library's
`inertiaFixedField F` with its normalized valuation `MaximalUnramified.valuation F`), `G` a
connected reductive `K`-group with building data `B`, and `ℓ/K` a finite Galois extension that
splits a maximal torus `T ⊇ S` of `G`. The KP 7.9.2 embedding `B(G) → B(G_ℓ)` exists, is
unique, and is injective.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance scalarExtensionStatementAffine {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

/-- **KP 7.9.2 for a finite Galois extension of `K = F^ur`.** Let `F` be a nonarchimedean local
field, `K = F^ur` with its normalized valuation `v`, `G` a connected reductive `K`-group with
building data `B` (maximal split torus `S`), and `t : T → G` a maximal torus with
`s : S → T`, `s ≫ t = B.i`. Let `ℓ/K` be a finite Galois extension with a normalized
(surjective) valuation `vℓ` and ramification index `e` (`vℓ(a) = v(a)^e` for `a ∈ K`) such that
`T_ℓ` is a maximal split torus of `G_ℓ`, and let `D` be an apartment class of `(G_ℓ, T_ℓ)` for
`vℓ`. Then there is exactly one `θ : B(G) → B(G_ℓ)` satisfying `IsGaloisScalarExtension`, and
every such `θ` is injective. -/
def GaloisScalarExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F G)
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) (t : T.toGrp ⟶ G)
    (s : B.S ⟶ T), CommGroupScheme.groupHom s ≫ t = B.i → IsMaximalTorus t →
    ∀ (ℓ : Type u) [Field ℓ] [Algebra (inertiaFixedField F) ℓ]
      [FiniteDimensional (inertiaFixedField F) ℓ] [IsGalois (inertiaFixedField F) ℓ]
      (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))), Function.Surjective vℓ →
    ∀ e : ℕ, (∀ a : inertiaFixedField F,
        vℓ (algebraMap (inertiaFixedField F) ℓ a) = MaximalUnramified.valuation F a ^ e) →
    ∀ (hT : IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t)),
      haveI : Mono ((GroupScheme.baseChange
          (algebraBaseMap (inertiaFixedField F) ℓ)).map t).hom.hom.left :=
        mono_of_isMaximalSplitTorus hT
      ∀ (D : KPApartmentData
          (S := (CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) ℓ)).map t)
          (IntegerValuation.order vℓ)),
        (∃! θ : B.ReducedBuilding → D.ReducedBuilding,
          IsGaloisScalarExtension ℓ vℓ t B s D e θ) ∧
        ∀ θ : B.ReducedBuilding → D.ReducedBuilding,
          IsGaloisScalarExtension ℓ vℓ t B s D e θ → Function.Injective θ

end Langlands.Geometry.Building
