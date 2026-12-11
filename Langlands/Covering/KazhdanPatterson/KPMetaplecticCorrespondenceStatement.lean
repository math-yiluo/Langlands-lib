import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.Representation.Classification.ConstituentRelations

/-! # The metaplectic correspondence for essentially square-integrable representations -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Flicker and Kazhdan, *Metaplectic correspondence*, §26, Theorem, in the form of Zou,
*Local metaplectic correspondence and applications*, Proposition 3.6 for the full group
`GL_r(F)`. Let `F` have characteristic zero and contain `n` distinct `n`-th roots of unity. Fix
a character `ω` of `Fˣ` and a genuine character `ω̃` of the centre of the Kazhdan–Patterson
cover with `ω̃(s(zⁿ)) = ω(z)`.
Every irreducible essentially square-integrable representation `π` of `GL_r(F)` with central
character `ω` has, up to isomorphism, exactly one genuine irreducible essentially
square-integrable `π̃` with central character `ω̃` lifting to `π` (`IsKPCharacterLift`).
Conversely, every such `π̃` lifts to exactly one such `π`, up to equivalence. -/
def KPMetaplecticCorrespondenceStatement : Prop :=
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
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    -- Genuine irreducible essentially square-integrable representations with central
    -- character `ω̃`.
    let CoverSquareIntegrable (L : Rep) : Prop :=
      L.obj.IsIrreducible ∧
        (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) ∧
        HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt
    -- Irreducible essentially square-integrable representations of `GL_r(F)` with central
    -- character `ω`.
    let LinearSquareIntegrable (W : Type) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear r F) W) : Prop :=
      π.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable π ∧
        HasScalarCharacter π GeneralLinear.scalar ω
    (∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear r F) W),
      LinearSquareIntegrable W π →
        ∃ L : Rep, CoverSquareIntegrable L ∧
          IsKPCharacterLift hn K H c D ε L.obj.representation π ∧
          ∀ L' : Rep, CoverSquareIntegrable L' →
            IsKPCharacterLift hn K H c D ε L'.obj.representation π → Nonempty (L ≅ L')) ∧
    (∀ L : Rep, CoverSquareIntegrable L →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ (GeneralLinear r F) W),
        LinearSquareIntegrable W π ∧ IsKPCharacterLift hn K H c D ε L.obj.representation π ∧
          ∀ (W' : Type) [AddCommGroup W'] [Module ℂ W']
            (π' : Representation ℂ (GeneralLinear r F) W'),
            LinearSquareIntegrable W' π' →
              IsKPCharacterLift hn K H c D ε L.obj.representation π' →
                Nonempty (π.Equiv π'))

end Langlands.KazhdanPatterson
