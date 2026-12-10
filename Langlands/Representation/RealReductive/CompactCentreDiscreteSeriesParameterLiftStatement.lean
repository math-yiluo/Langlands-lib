import Langlands.Representation.RealReductive.CompactCartanCharacterDataStatement
import Langlands.Representation.RealReductive.CompactCentreCartanCharacter

/-! # Lifting shifted parameters through a compact central product -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The shifted derived Cartan character and a connected-centre character with equal
restrictions to their intersection determine a regular parameter of the full group. -/
def CompactCentreDiscreteSeriesParameterLiftStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  CompactCartanCharacterDataStatement R →
  ∀ (P : CompactCentreDerivedProduct R) (𝔱 : LieSubalgebra ℝ R.lieAlgebra),
    R.IsCompactCartan 𝔱 → ∀ (C : P.CartanData 𝔱),
    let B := P.derivedGroup.compactCartanSubgroup C.cartan
    let T := centreIdentityComponent G
    ∀ (ν : C.cartan →ₗ[ℝ] ℂ), P.derivedGroup.IsRegularParameter C.cartan ν →
    ∀ (ξ : B →* ℂˣ), Continuous ξ →
    P.derivedGroup.IsCharacterDifferential C.cartan ξ
      (ν - RealReductiveGroup.rho (P.derivedGroup.positiveRootsOfForm C.cartan ν)) →
    ∀ (χ : T →* ℂˣ), Continuous χ →
    (∀ (d : B) (z : T), ((d : commutator G) : G) = (z : G) → ξ d = χ z) →
    ∃ η : LieAlgebra.center ℝ R.lieAlgebra →ₗ[ℝ] ℂ,
      P.IsCentreCharacterDifferential χ η ∧
      let lam := C.extendCartanForm ν η
      R.IsHarishChandraParameter 𝔱 lam ∧ R.IsRegularParameter 𝔱 lam ∧
      ∃ ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ, Continuous ψ ∧
        R.IsCharacterDifferential 𝔱 ψ (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)) ∧
        ∀ (d : B) (z : T), ψ (C.cartanCentreMultiplication (d, z)) = ξ d * χ z

end Langlands.RealReductive
