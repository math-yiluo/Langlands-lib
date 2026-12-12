import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.ConstituentRelations

/-! # A genuine representation is determined by its central character and its lift -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Remark 3.2, for the full group
`GL_r(F)`, `r > 0`, over a nonarchimedean local field `F` of characteristic zero containing `n`
distinct `n`-th roots of unity, and the Kazhdan–Patterson cover `G̃` of `GL_r(F)` with cover
parameter `c`. Two genuine representations `π̃`, `π̃'` of `G̃` with the same central character
`ω̃` that both lift to the same representation `π` of `GL_r(F)` (`IsKPCharacterLift`, which
includes the irreducibility and admissibility of all three) are isomorphic. -/
def KPCoverLiftUniquenessStatement : Prop :=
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
      (ωt : Subgroup.center G.Extension →* ℂˣ),
    letI := D.topology
    ∀ (L L' : KPGenuineSmoothRep.{0, 0} G D.topology ε)
      (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt →
      HasScalarCharacter L'.obj.representation (Subgroup.center G.Extension).subtype ωt →
      IsKPCharacterLift hn K H c D ε L.obj.representation π →
      IsKPCharacterLift hn K H c D ε L'.obj.representation π →
      Nonempty (L ≅ L')

end Langlands.KazhdanPatterson
