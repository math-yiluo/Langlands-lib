import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements

/-! # Prescribing the restrictions of a homomorphism on a Moy–Prasad quotient -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- In the range `0 < r ≤ s ≤ 2r`, homomorphisms on the depth-`r` torus image and
indivisible root blocks into a commutative group extend uniquely to `G(K)_{x,r}` with
`G(K)_{x,s}` in the kernel, provided each homomorphism kills its depth-`s` factor. -/
def UnramifiedMoyPrasadRestrictionAssemblyStatement : Prop :=
  UnramifiedMoyPrasadOrderedFactorsStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (r s : ℝ≥0), 0 < r → r ≤ s → s ≤ 2 * r →
    ∀ (A : Type u) [CommGroup A],
    let T := B.torusImageWith (B.minimalCongruentTorusFiltration hT)
    let U := fun (t : ℝ≥0) (a : B.IndivisibleRoot) => B.rootBlockSubgroup x t a.1
    let J := B.minimalCongruentMoyPrasad hT x
    ∀ (τ : T r →* A) (ρ : ∀ a : B.IndivisibleRoot, U r a →* A),
      (T s).subgroupOf (T r) ≤ τ.ker →
      (∀ a, (U s a).subgroupOf (U r a) ≤ (ρ a).ker) →
      ∃! φ : J r →* A,
        (J s).subgroupOf (J r) ≤ φ.ker ∧
        (∀ z : T r, ∃ hz : (z : rationalPoints H) ∈ J r, φ ⟨z, hz⟩ = τ z) ∧
        ∀ (a : B.IndivisibleRoot) (g : U r a),
          ∃ hg : (g : rationalPoints H) ∈ J r, φ ⟨g, hg⟩ = ρ a g

end Langlands.Geometry.Building
