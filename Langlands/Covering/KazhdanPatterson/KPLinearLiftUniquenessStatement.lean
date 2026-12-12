import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.ConstituentRelations

/-! # Uniqueness of essentially square-integrable lifts -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Remark 3.3, for the full group
`GL_r(F)` and the Kazhdan–Patterson cover with parameter `c`. Let `F` have characteristic zero
and contain `n` distinct `n`-th roots of unity. If a genuine irreducible representation `π̃` of
the cover lifts (`IsKPCharacterLift`) to two irreducible essentially square-integrable
representations `π₁` and `π₂` of `GL_r(F)` whose central characters are trivial on `μ_n`, then
`π₁` and `π₂` are equivalent. -/
def KPLinearLiftUniquenessStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (V : Type) [AddCommGroup V] [Module ℂ V] (πt : Representation ℂ G.Extension V)
      (W₁ : Type) [AddCommGroup W₁] [Module ℂ W₁] (π₁ : Representation ℂ (GeneralLinear r F) W₁)
      (W₂ : Type) [AddCommGroup W₂] [Module ℂ W₂] (π₂ : Representation ℂ (GeneralLinear r F) W₂)
      (ω₁ ω₂ : Fˣ →* ℂˣ),
      JacquetLanglands.IsEssentiallySquareIntegrable π₁ →
      HasScalarCharacter π₁ GeneralLinear.scalar ω₁ → (∀ ζ : rootsOfUnity n F, ω₁ ζ = 1) →
      JacquetLanglands.IsEssentiallySquareIntegrable π₂ →
      HasScalarCharacter π₂ GeneralLinear.scalar ω₂ → (∀ ζ : rootsOfUnity n F, ω₂ ζ = 1) →
      IsKPCharacterLift hn K H c D ε πt π₁ → IsKPCharacterLift hn K H c D ε πt π₂ →
        Nonempty (π₁.Equiv π₂)

end Langlands.KazhdanPatterson
