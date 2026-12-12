import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # Essentially square-integrable genuine representations are segment cosocles -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.16, last sentence,
for the Kazhdan–Patterson covers `G̃_r` of `GL_r(F)` with cover parameter `c`, over a
nonarchimedean local field `F` of characteristic zero containing `n` distinct `n`-th roots of
unity: every genuine irreducible essentially square-integrable representation of `G̃_r`, `r > 0`,
is isomorphic to the cosocle `L(Δ)_ω` (`IsKPSegmentHead`) of the product attached to a segment
`Δ = [a, b]_ρ̃` of a genuine irreducible cuspidal representation `ρ̃`, for some character `ω` of
the centre of `G̃_{deg Δ}`, with `deg Δ = r`. -/
def KPEssentiallySquareIntegrableSegmentHeadStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ), 0 < r →
    ∀ L : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε,
      -- `L` is irreducible and essentially square-integrable modulo the centre.
      (letI := (D r).topology
       letI := (D r).isTopologicalGroup
       let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
       letI : MeasurableSpace Q := borel Q
       letI : BorelSpace Q := ⟨rfl⟩
       L.obj.IsIrreducible ∧
         ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
      ∃ (Δ : KPCuspidalSegment.{0, 0} hn hA K H c D ε)
        (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
        (L' : KPGenuineSmoothRep.{0, 0} (G Δ.val.degree) (D Δ.val.degree).topology ε),
        IsKPSegmentHead hn hA K H c D ε Δ.val ω L' ∧
          (⟨Δ.val.degree, (letI := (D Δ.val.degree).topology; L'.obj.isoClass)⟩ :
            Σ s : ℕ, letI := (D s).topology;
              SmoothRep.IsoClass.{0, 0, 0} ℂ (G s).Extension) =
            ⟨r, (letI := (D r).topology; L.obj.isoClass)⟩

end Langlands.KazhdanPatterson
