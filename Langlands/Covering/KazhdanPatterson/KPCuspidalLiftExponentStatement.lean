import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # The reducibility exponent of a cuspidal lift -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.14 (3), together with
the relation `MC(ρ̃ ν^t) = MC(ρ̃) ν^(n t)` used in its proof, for the Kazhdan–Patterson covers
`G s` of `GL_s(F)` with parameter `c`. Let `F` have characteristic zero and contain `n` distinct
`n`-th roots of unity. Let `ρ̃` be a genuine irreducible quasicuspidal representation of the
cover of `GL_{r₀}(F)` lifting (`IsKPCharacterLift`) to `L(Δ₀)` for a segment `Δ₀` of `GL` of
degree `r₀`, whose central character is trivial on `μ_n`. Then:

1. every reducibility exponent `s(ρ̃)` of `ρ̃` (`IsKPReducibilityExponent`) equals `m₀ / n`,
   where `m₀` is the length of `Δ₀`;
2. for every real `t`, the twist `ρ̃ ν^t` (`kpRealPowerTwist`) lifts to every `L(ν^(n t) Δ₀)`. -/
def KPCuspidalLiftExponentStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData :=
      LocalFieldData.ofInstances F
    ∀ (r₀ : ℕ) (hr₀ : 0 < r₀) (ρt : KPGenuineSmoothRep.{0, 0} (G r₀) (D r₀).topology ε),
      (letI := (D r₀).topology; ρt.obj.IsIrreducible) →
      (letI := (D r₀).topology;
        IsKPQuasicuspidal (G r₀) (D r₀) hn ρt.obj.representation) →
    ∀ (Δ₀ : Segment.{0, 0} T) (h : r₀ = Δ₀.degree)
      (π₀ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₀.degree F)),
      IsSegmentHead T Δ₀ π₀ →
    ∀ ω₀ : Fˣ →* ℂˣ, HasScalarCharacter π₀.representation GeneralLinear.scalar ω₀ →
      (∀ ζ : rootsOfUnity n F, ω₀ ζ = 1) →
      IsKPCharacterLift hn (K r₀) H c (D r₀) ε
        (letI := (D r₀).topology; ρt.obj.representation)
        (π₀.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) →
      -- Part 1: the reducibility exponent.
      (∀ x : ℝ, IsKPReducibilityExponent hn hA K H c D ε hr₀ ρt x →
        x = (Δ₀.length : ℝ) / n) ∧
      -- Part 2: lifts of the real twists.
      ∀ (t : ℝ) (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₀.degree F)),
        IsSegmentHead T (Δ₀.twist ((n : ℝ) * t)) π →
        IsKPCharacterLift hn (K r₀) H c (D r₀) ε
          (letI := (D r₀).topology;
            ((kpRealPowerTwist (inl (G r₀)) (projection (G r₀)) (D r₀).continuous_projection
              (projection_inl (G r₀)) ε t).obj ρt).obj.representation)
          (π.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom)

end Langlands.KazhdanPatterson
