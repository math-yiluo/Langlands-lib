import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # Maximal Jacquet modules of lifts of essentially square-integrable representations -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.10 (2) for the
maximal standard parabolic subgroups `P_{(l, r - l)}` of `GL_r(F)`, combined with Proposition 3.4,
Remark 3.3 for the Levi subgroup `GL_l × GL_{r-l}` and Zelevinsky's formula for the Jacquet
modules of `L(Δ)`, for the Kazhdan–Patterson covers `G s` of `GL_s(F)` with parameter `c`.
Let `F` have characteristic zero and contain `n` distinct `n`-th roots of unity. Let `Δ` be a
segment of `GL` with base `ρ` of rank `R` and length `m`, let `A` represent `ρ` with central
character `ω_ρ`, let `π = L(Δ)` (`IsSegmentHead`) have central character trivial on `μ_n`, and
let `π̃` be a genuine irreducible essentially square-integrable representation of the cover of
`GL_r(F)`, `r = mR`, lifting to `π` (`IsKPCharacterLift`, after the identification of `GL_r` with
`GL_{deg Δ}`). For `0 < l < r`:

1. the normalized Jacquet module of `π̃` along `(l, r - l)` is nonzero exactly when `R ∣ l`
   and `ω_ρ ^ (l / R)` is trivial on `μ_n`;
2. if the normalized Jacquet module of `π̃` along `(r₁, r₂)` is a metaplectic tensor product,
   for some character of the centre, of genuine irreducible `σ̃₁` and `σ̃₂` lifting to `L(Δ₁)`
   and `L(Δ₂)` (`deg Δᵢ = rᵢ`) with central characters trivial on `μ_n`, then
   `Δ₂ = [ρ, ν^(m-q-1) ρ]` and `Δ₁ = [ν^(m-q) ρ, ν^(m-1) ρ]`, where `q` is the length of `Δ₁`. -/
def KPHeadMaximalJacquetLiftStatement : Prop :=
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
    ∀ (Δ : Segment.{0, 0} T)
      (A : GeneralLinear.SupercuspidalRep.{0, 0} (F := F) (n := Δ.rank)),
      Δ.base.IsRepresentedBy A →
    ∀ ωρ : Fˣ →* ℂˣ, HasScalarCharacter A.obj.representation GeneralLinear.scalar ωρ →
    ∀ π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F), IsSegmentHead T Δ π →
    ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π.representation GeneralLinear.scalar ω →
      (∀ ζ : rootsOfUnity n F, ω ζ = 1) →
    ∀ (r : ℕ) (hΔ : r = Δ.degree),
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε,
      L.obj.IsIrreducible →
      (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
      IsKPCharacterLift hn (K r) H c (D r) ε L.obj.representation
        (π.representation.comp (GeneralLinear.reindex (finCongr hΔ)).toMonoidHom) →
      -- Part 1: nonvanishing of the Jacquet module along `(l, r - l)`.
      (∀ (l : ℕ) (hl : 0 < l) (hlr : l < r),
        Nontrivial ((kpNormalizedJacquet (G r) (D r) hn ε
            (BlockShape.ofPair l (r - l) hl (Nat.sub_pos_of_lt hlr)
              (Nat.add_sub_cancel' hlr.le))).obj L).obj ↔
          Δ.rank ∣ l ∧ ∀ ζ : rootsOfUnity n F, ωρ ζ ^ (l / Δ.rank) = 1) ∧
      -- Part 2: the segments of the lifts of the factors of the Jacquet module.
      ∀ (Δ₁ Δ₂ : Segment.{0, 0} T) (π₁ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₁.degree F))
        (π₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₂.degree F)) (ω₁ ω₂ : Fˣ →* ℂˣ),
        IsSegmentHead T Δ₁ π₁ → HasScalarCharacter π₁.representation GeneralLinear.scalar ω₁ →
          (∀ ζ : rootsOfUnity n F, ω₁ ζ = 1) →
        IsSegmentHead T Δ₂ π₂ → HasScalarCharacter π₂.representation GeneralLinear.scalar ω₂ →
          (∀ ζ : rootsOfUnity n F, ω₂ ζ = 1) →
      ∀ (r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : r₁ = Δ₁.degree) (h₂ : r₂ = Δ₂.degree)
        (h : r₁ + r₂ = r)
        (σ₁ : KPGenuineSmoothRep.{0, 0} (G r₁) (D r₁).topology ε)
        (σ₂ : KPGenuineSmoothRep.{0, 0} (G r₂) (D r₂).topology ε),
        (letI := (D r₁).topology; σ₁.obj.IsIrreducible) →
        (letI := (D r₂).topology; σ₂.obj.IsIrreducible) →
        IsKPCharacterLift hn (K r₁) H c (D r₁) ε
          (letI := (D r₁).topology; σ₁.obj.representation)
          (π₁.representation.comp (GeneralLinear.reindex (finCongr h₁)).toMonoidHom) →
        IsKPCharacterLift hn (K r₂) H c (D r₂) ε
          (letI := (D r₂).topology; σ₂.obj.representation)
          (π₂.representation.comp (GeneralLinear.reindex (finCongr h₂)).toMonoidHom) →
      ∀ (ωt : Subgroup.center (G r).Extension →* ℂˣ)
        (m : NormalizedTwoCocycle.MapData
          (blockLeviCocycle (BlockShape.ofPair r₁ r₂ hr₁ hr₂ h)
            (fun i => K ((BlockShape.ofPair r₁ r₂ hr₁ hr₂ h).size i)) H c)
          (G r) (MonoidHom.id (rootsOfUnity n F))
          ((BlockShape.ofPair r₁ r₂ hr₁ hr₂ h).leviEmbedding F)),
        IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r₁ r₂ hr₁ hr₂ h) n (G r) hn (D r) ε
            (fun i => K ((BlockShape.ofPair r₁ r₂ hr₁ hr₂ h).size i)) H c m hA
            (fun i => D ((BlockShape.ofPair r₁ r₂ hr₁ hr₂ h).size i)) Nat.zero_lt_two
            (blockPairFamily (T := fun s => KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε)
              hr₁ hr₂ h σ₁ σ₂)
            ωt
            ((kpNormalizedJacquet (G r) (D r) hn ε (BlockShape.ofPair r₁ r₂ hr₁ hr₂ h)).obj L) →
          Δ₂.base = Δ.base ∧ Δ₁.base = Δ.base.twist (Δ₂.length : ℝ) ∧
            Δ₁.length + Δ₂.length = Δ.length

end Langlands.KazhdanPatterson
