import Langlands.Representation.RealReductive.CompactCentreCartanCharacter
import Langlands.Representation.RealReductive.CompactCentreDerivedRestriction

/-! # Extending the compact Cartan character formula -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R}

/-- The compact Cartan formula extends along the central product when the numerator
characters agree with the torus character on the overlap. -/
def CompactCentreCartanFormulaExtensionStatement (C : P.CartanData 𝔱) : Prop :=
  let D := P.derivedGroup
  let B := D.compactCartanSubgroup C.cartan
  let T := centreIdentityComponent G
  let N := weylNormalizer (Subgroup.connectedComponentOfOne (commutator G)) B
  ∀ {ν : C.cartan →ₗ[ℝ] ℂ} {η : LieAlgebra.center ℝ R.lieAlgebra →ₗ[ℝ] ℂ}
    {χ : T →* ℂˣ} {ΘD : D.zeroGroup → ℂ} {Θ : R.zeroGroup → ℂ},
    Continuous χ → P.IsCentreCharacterDifferential χ η →
    D.IsDiscreteSeriesCharacterFormula C.cartan ν ΘD →
    (∀ (n : N) (hn : ∀ X ∈ C.cartan, D.adjoint (n : commutator G)⁻¹ X ∈ C.cartan)
      (ξ : B →* ℂˣ),
      D.IsCharacterDifferential C.cartan ξ
        (D.weylAct C.cartan n hn ν - RealReductiveGroup.rho (D.positiveRootsOfForm C.cartan ν)) →
      ∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ d = χ z) →
    (∀ (d : D.zeroGroup) (z : T), D.IsRegular (d : commutator G) →
      Θ (P.zeroGroupMultiplication (d, z)) = (χ z : ℂ) * ΘD d) →
    R.IsDiscreteSeriesCharacterFormula 𝔱 (C.extendCartanForm ν η) Θ

end Langlands.RealReductive
