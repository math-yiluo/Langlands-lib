import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.Classification.Tempered
import Langlands.AllFieldBZ.Representation.Induction.BlockFactors

/-! # The metaplectic correspondence for essentially tempered representations -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.20, for the full
group `GL_r(F)`. Let `F` have characteristic zero and contain `n` distinct `n`-th roots of unity.
Fix a character `ω` of `Fˣ` and a genuine character `ω̃` of the centre of the Kazhdan–Patterson
cover with `ω̃(s(zⁿ)) = ω(z)`.
Call an irreducible essentially tempered representation `π` of `GL_r(F)` metic if
`π ≅ ρ₁ × ⋯ × ρ_l` with irreducible essentially square-integrable `ρᵢ` whose central characters
are trivial on `μ_n`. Every metic irreducible essentially tempered `π` with central character
`ω` has, up to isomorphism, exactly one genuine irreducible essentially tempered `π̃` with
central character `ω̃` lifting to it (`IsKPCharacterLift`). Conversely, every genuine
irreducible essentially tempered `π̃` with central character `ω̃` lifts to some metic
irreducible essentially tempered `π` with central character `ω`. -/
def KPTemperedCorrespondenceStatement : Prop :=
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
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ a : rootsOfUnity n F, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let QL := GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F)
    letI : MeasurableSpace QL := borel QL
    letI : BorelSpace QL := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    -- Genuine irreducible essentially tempered representations with central character `ω̃`;
    -- the exponent is a real power of `|det|` pulled back to the cover.
    let CoverTempered (L : Rep) : Prop :=
      L.obj.IsIrreducible ∧
        (∀ (μ : Measure Q) [μ.IsHaarMeasure],
          IsEssentiallyTemperedModCenter
            ((JacquetLanglands.determinantNorm F r).comp (projection G))
            L.obj.representation μ) ∧
        HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt
    -- `π ≅ ρ₁ × ⋯ × ρ_l` with irreducible essentially square-integrable `ρᵢ` whose central
    -- characters are trivial on `μ_n`.
    let IsMetic (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
      ∃ (B : GeneralLinear.BlockShape r) (V : Fin B.length → Type)
        (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
        (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
        (ωρ : Fin B.length → Fˣ →* ℂˣ),
        (∀ i, (ρ i).IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable (ρ i) ∧
          HasScalarCharacter (ρ i) GeneralLinear.scalar (ωρ i) ∧
          ∀ ζ : rootsOfUnity n F, ωρ i ζ = 1) ∧
        Nonempty (π.Equiv (T.normalizedProductInduced B ρ))
    -- Metic irreducible essentially tempered representations of `GL_r(F)` with central
    -- character `ω`.
    let LinearTempered (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
      π.IsIrreducible ∧
        (∀ (μ : Measure QL) [μ.IsHaarMeasure],
          IsEssentiallyTemperedModCenter (JacquetLanglands.determinantNorm F r) π μ) ∧
        HasScalarCharacter π GeneralLinear.scalar ω ∧ IsMetic W π
    (∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      LinearTempered W π →
        ∃ L : Rep, CoverTempered L ∧
          IsKPCharacterLift hn K H c D ε L.obj.representation π ∧
          ∀ L' : Rep, CoverTempered L' →
            IsKPCharacterLift hn K H c D ε L'.obj.representation π → Nonempty (L ≅ L')) ∧
    (∀ L : Rep, CoverTempered L →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ (GeneralLinear r F) W),
        LinearTempered W π ∧ IsKPCharacterLift hn K H c D ε L.obj.representation π)

end Langlands.KazhdanPatterson
