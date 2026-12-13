import Langlands.Covering.KazhdanPatterson.KPCharacterLiftLinearUniquenessStatement
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPSegment

set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Weakly equivalent genuine inputs give equivalent essentially square-integrable linear
outputs when both scalar characters are trivial on the roots of unity of order dividing `n`. -/
def KPWeakLinearLiftUniquenessStatement : Prop :=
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
      (L L' : KPGenuineSmoothRep.{0, 0} G D.topology ε),
    letI := D.topology
    IsKPWeaklyEquivalent (inl G) (projection G) D.continuous_projection
      (NormalizedTwoCocycle.Extension.projection_inl G) n hn ε L L' →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W)
      (W' : Type) [AddCommGroup W'] [Module ℂ W'] (π' : Representation ℂ (GeneralLinear r F) W')
      (ω ω' : Fˣ →* ℂˣ),
      JacquetLanglands.IsEssentiallySquareIntegrable π →
      HasScalarCharacter π GeneralLinear.scalar ω → (∀ a : rootsOfUnity n F, ω a = 1) →
      JacquetLanglands.IsEssentiallySquareIntegrable π' →
      HasScalarCharacter π' GeneralLinear.scalar ω' → (∀ a : rootsOfUnity n F, ω' a = 1) →
      IsKPCharacterLift hn K H c D ε L.obj.representation π →
      IsKPCharacterLift hn K H c D ε L'.obj.representation π' →
      Nonempty (π.Equiv π')

end Langlands.KazhdanPatterson
