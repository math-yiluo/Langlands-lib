import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # Products of square-integrable genuine representations are tempered -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The temperedness step of the proof of Zou, *Local metaplectic correspondence and
applications*, Proposition 3.17 (the sentence after Lemma 3.18): parabolic induction of a
square-integrable representation is tempered (Waldspurger, *La formule de Plancherel pour les
groupes p-adiques*, Lemma III.2.3, whose argument through exponents holds for finite central
extensions by Ban and Jantzen, Theorems 3.4 and 3.5).

For the Kazhdan–Patterson covers `G̃_s` of `GL_s(F)` with cover parameter `c`, over a
nonarchimedean local field `F` of characteristic zero containing `n` distinct `n`-th roots of
unity: let `B = (r₁, …, r_k)` be a block shape of `r` with at least one block, `π̃ᵢ` genuine
irreducible representations of `G̃_{rᵢ}` that are square-integrable modulo the centre, and `ω̃`
a character of the centre of `G̃_r`. Every product `(π̃₁ × ⋯ × π̃_k)_ω̃` (`IsKPInducedProduct`) is
tempered modulo the centre of `G̃_r`, for every Haar measure on the quotient by the centre. -/
def KPSquareIntegrableProductTemperedStatement : Prop :=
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
    -- Irreducible genuine representations of `G̃_s`, square-integrable modulo the centre.
    let SquareIntegrable (s : ℕ) (π : KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε) : Prop :=
      letI := (D s).topology
      letI := (D s).isTopologicalGroup
      let Q := (G s).Extension ⧸ Subgroup.center (G s).Extension
      letI : MeasurableSpace Q := borel Q
      letI : BorelSpace Q := ⟨rfl⟩
      π.obj.IsIrreducible ∧
        ∀ (μ : Measure Q) [μ.IsHaarMeasure], π.obj.IsSquareIntegrableModuloCenter μ
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (π : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
      (∀ i, SquareIntegrable (B.size i) (π i)) →
      IsKPInducedProduct hn hA K H c D ε B hB π ω P →
      letI := (D r).topology
      let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
      letI : MeasurableSpace Q := borel Q
      ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter P.obj.representation μ

end Langlands.KazhdanPatterson
