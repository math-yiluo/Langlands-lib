import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.ConstituentRelations

/-! # Genuine representations are determined by their characters at the star elements -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open Langlands.JacquetLanglands (IsRegularSemisimple HasCharacterValue)

attribute [local instance] trivialCoefficientAction

/-- Two genuine irreducible admissible representations of the Kazhdan–Patterson cover of
`GL_r(F)` with the same central character are isomorphic if they have a common character value
at `x* = kpTwistedStarMap hn K H c x` for each `x` with `xⁿ` regular semisimple.
The criterion comes from the vanishing remark after the definition of lifting in
Flicker–Kazhdan, §26, and the linear independence of irreducible characters. -/
def KPStarCharacterDeterminationStatement : Prop :=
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
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ L L' : KPGenuineSmoothRep.{0, 0} G D.topology ε,
      L.obj.IsIrreducible → L'.obj.IsIrreducible →
      HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt →
      HasScalarCharacter L'.obj.representation (Subgroup.center G.Extension).subtype ωt →
      ∀ (hL : IsAdmissible L.obj.representation) (hL' : IsAdmissible L'.obj.representation),
      (∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
        ∃ a : ℂ, HasCharacterValue L.obj.representation hL (kpTwistedStarMap hn K H c x) a ∧
          HasCharacterValue L'.obj.representation hL' (kpTwistedStarMap hn K H c x) a) →
      Nonempty (L ≅ L')

end Langlands.KazhdanPatterson
