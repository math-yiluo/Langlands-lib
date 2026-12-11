import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # The metaplectic correspondence on cuspidal and essentially square-integrable representations -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.16, for the
Kazhdan–Patterson covers of `GL_r(F)`. Let `F` have characteristic zero and contain `n` distinct
`n`-th roots of unity. Let `π = L(ρ, [a, b])` be the essentially square-integrable representation of `GL_r(F)` attached to a
segment of `m = b - a + 1` twists of a supercuspidal `ρ`, with central character `ω` trivial on
`μ_n`, and let `s` be the order of the restriction to `μ_n` of the central character of `ρ`.

1. If `π` is the lift (`IsKPCharacterLift`) of a genuine irreducible cuspidal representation, then
   `s = m`. Conversely, if `s = m`, every genuine irreducible essentially square-integrable
   representation lifting to `π` is cuspidal.
2. Let `m = m' s` and let `ρ̃` be a genuine irreducible cuspidal representation of the cover of
   `GL_{rs/m}(F)` lifting to `L(ρ, [a, a + s - 1])`. For every genuine character `ω̃` of the centre
   with `ω̃(s(zⁿ)) = ω(z)`, the representation `L(ρ̃, [0, m' - 1])_ω̃` exists and lifts to `π`.

Conversely, every genuine irreducible essentially square-integrable representation of the cover
of `GL_r(F)` is isomorphic to some `L(ρ̃, [0, m' - 1])_ω̃` with `ρ̃` cuspidal on the cover of
`GL_{r/m'}(F)`. -/
def KPSegmentHeadCorrespondenceStatement : Prop :=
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
    -- Genuine irreducible essentially square-integrable representations of the cover of `GL_r`.
    let CoverSquareIntegrable (r : ℕ)
        (L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε) : Prop :=
      letI := (D r).topology
      letI := (D r).isTopologicalGroup
      let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
      letI : MeasurableSpace Q := borel Q
      letI : BorelSpace Q := ⟨rfl⟩
      L.obj.IsIrreducible ∧
        ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ
    (∀ (Δ : Segment.{0, 0} T)
      (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ.rank)),
        Δ.base.IsRepresentedBy A →
      ∀ ωρ : Fˣ →* ℂˣ, HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ →
      ∀ π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F), IsSegmentHead T Δ π →
      ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π.representation GeneralLinear.scalar ω →
        (∀ ζ : rootsOfUnity n F, ω ζ = 1) →
      let s := orderOf (ωρ.comp (rootsOfUnity n F).subtype)
      -- Part 1: lifts of cuspidal representations.
      (letI := (D Δ.degree).topology
       ∀ L : KPGenuineSmoothRep.{0, 0} (G Δ.degree) (D Δ.degree).topology ε,
        L.obj.IsIrreducible →
        IsKPQuasicuspidal (G Δ.degree) (D Δ.degree) hn L.obj.representation →
        IsKPCharacterLift hn (K Δ.degree) H c (D Δ.degree) ε L.obj.representation
          π.representation →
        s = Δ.length) ∧
      (letI := (D Δ.degree).topology
       s = Δ.length →
        ∀ L : KPGenuineSmoothRep.{0, 0} (G Δ.degree) (D Δ.degree).topology ε,
          CoverSquareIntegrable Δ.degree L →
          IsKPCharacterLift hn (K Δ.degree) H c (D Δ.degree) ε L.obj.representation
            π.representation →
          IsKPQuasicuspidal (G Δ.degree) (D Δ.degree) hn L.obj.representation) ∧
      -- Part 2: lifts of the cosocles `L(ρ̃, [0, m' - 1])_ω̃`.
      (∀ (hs : 0 < s) (Δt : KPCuspidalSegment.{0, 0} hn hA K H c D ε),
        Δt.val.start = 0 → Δt.val.length * s = Δ.length →
        let Δs : Segment.{0, 0} T := ⟨Δ.base, s, hs⟩
        ∀ (h₁ : Δt.val.rank = Δs.degree) (h₂ : Δt.val.degree = Δ.degree)
          (πs : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δs.degree F)),
        IsSegmentHead T Δs πs →
        IsKPCharacterLift hn (K Δt.val.rank) H c (D Δt.val.rank) ε
          (letI := (D Δt.val.rank).topology; Δt.val.base.obj.representation)
          (πs.representation.comp (GeneralLinear.reindex (finCongr h₁)).toMonoidHom) →
        ∀ ωt : Subgroup.center (G Δt.val.degree).Extension →* ℂˣ,
          (∀ a : rootsOfUnity n F,
            ωt ⟨inl (G Δt.val.degree) a, (G Δt.val.degree).inl_mem_center a⟩ = ε.val a) →
          (∀ z : Fˣ, ωt ⟨scalarPowerLift (G Δt.val.degree) n z,
            scalarPowerLift_mem_center (G Δt.val.degree) n hA z⟩ = ω z) →
        -- The cosocle `L(ρ̃, [0, m' - 1])_ω̃` exists, and it lifts to `π`.
        (∃ L : KPGenuineSmoothRep.{0, 0} (G Δt.val.degree) (D Δt.val.degree).topology ε,
          IsKPSegmentHead hn hA K H c D ε Δt.val ωt L) ∧
        ∀ L : KPGenuineSmoothRep.{0, 0} (G Δt.val.degree) (D Δt.val.degree).topology ε,
          IsKPSegmentHead hn hA K H c D ε Δt.val ωt L →
          IsKPCharacterLift hn (K Δt.val.degree) H c (D Δt.val.degree) ε
            (letI := (D Δt.val.degree).topology; L.obj.representation)
            (π.representation.comp (GeneralLinear.reindex (finCongr h₂)).toMonoidHom))) ∧
    -- Every genuine irreducible essentially square-integrable representation is a cosocle
    -- `L(ρ̃, [0, m' - 1])_ω̃`.
    (∀ r : ℕ, 0 < r →
      ∀ L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε, CoverSquareIntegrable r L →
        ∃ (Δt : KPCuspidalSegment.{0, 0} hn hA K H c D ε)
          (ωt : Subgroup.center (G Δt.val.degree).Extension →* ℂˣ)
          (L' : KPGenuineSmoothRep.{0, 0} (G Δt.val.degree) (D Δt.val.degree).topology ε),
          Δt.val.start = 0 ∧ IsKPSegmentHead hn hA K H c D ε Δt.val ωt L' ∧
            (⟨Δt.val.degree, (letI := (D Δt.val.degree).topology; L'.obj.isoClass)⟩ :
              Σ s : ℕ, letI := (D s).topology;
                SmoothRep.IsoClass.{0, 0, 0} ℂ (G s).Extension) =
              ⟨r, (letI := (D r).topology; L.obj.isoClass)⟩)

end Langlands.KazhdanPatterson
