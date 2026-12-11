import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # The tempered representations of the Kazhdan–Patterson covers -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

/-- Zou, *Local metaplectic correspondence and applications*, Proposition 3.17, for the
Kazhdan–Patterson covers `G̃_s` of `GL_s(F)` with cover parameter `c`, over a nonarchimedean
local field `F` of characteristic zero containing `n` distinct `n`-th roots of unity.
Call a genuine representation of `G̃_s` square-integrable if it is irreducible and its matrix
coefficients are square-integrable modulo the centre of `G̃_s` for a unitary central character,
and tempered if it is irreducible and tempered modulo the centre.

1. For a block shape `(r₁, …, r_k)` of `r`, square-integrable `π̃ᵢ` of `G̃_{rᵢ}` and a genuine
   character `ω̃` of `Z(G̃_r)`, every product `(π̃₁ × ⋯ × π̃_k)_ω̃` (`IsKPInducedProduct`) is
   tempered.
2. Every genuine tempered representation of `G̃_r`, `r > 0`, is such a product.
3. Two such products are isomorphic exactly when their characters agree and their factors
   agree, after a permutation of the blocks, up to weak equivalence. -/
def KPTemperedClassificationStatement : Prop :=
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
    -- Irreducible genuine representations of `G̃_s`, tempered modulo the centre.
    let Tempered (s : ℕ) (P : KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε) : Prop :=
      letI := (D s).topology
      let Q := (G s).Extension ⧸ Subgroup.center (G s).Extension
      letI : MeasurableSpace Q := borel Q
      P.obj.IsIrreducible ∧
        ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter P.obj.representation μ
    -- The factors of two block shapes agree after a permutation of the blocks, up to weak
    -- equivalence (Kaplan, Lapid and Zou, Definition 4.2).
    let FactorsMatch (r : ℕ) (B B' : BlockShape r)
        (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
        (π' : ∀ i : Fin B'.length,
          KPGenuineSmoothRep.{0, 0} (G (B'.size i)) (D (B'.size i)).topology ε) : Prop :=
      ∃ e : Fin B.length ≃ Fin B'.length, ∀ i, ∃ h : B.size i = B'.size (e i),
        letI := (D (B'.size (e i))).topology
        IsKPWeaklyEquivalent (inl (G (B'.size (e i)))) (projection (G (B'.size (e i))))
          (D (B'.size (e i))).continuous_projection (projection_inl (G (B'.size (e i)))) n hn ε
          (Eq.ndrec (motive := fun s => KPGenuineSmoothRep.{0, 0} (G s) (D s).topology ε)
            (π i) h)
          (π' (e i))
    (∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
        (π : ∀ i : Fin B.length,
          KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
        (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
      (∀ i, SquareIntegrable (B.size i) (π i)) →
        IsKPInducedProduct hn hA K H c D ε B hB π ω P → Tempered r P) ∧
    (∀ (r : ℕ), 0 < r → ∀ P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε,
      Tempered r P →
        ∃ (B : BlockShape r) (hB : 0 < B.length)
          (π : ∀ i : Fin B.length,
            KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
          (ω : Subgroup.center (G r).Extension →* ℂˣ),
          (∀ i, SquareIntegrable (B.size i) (π i)) ∧
            IsKPInducedProduct hn hA K H c D ε B hB π ω P) ∧
    ∀ (r : ℕ) (B B' : BlockShape r) (hB : 0 < B.length) (hB' : 0 < B'.length)
      (π : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (π' : ∀ i : Fin B'.length,
        KPGenuineSmoothRep.{0, 0} (G (B'.size i)) (D (B'.size i)).topology ε)
      (ω ω' : Subgroup.center (G r).Extension →* ℂˣ)
      (P P' : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
      (∀ i, SquareIntegrable (B.size i) (π i)) → (∀ i, SquareIntegrable (B'.size i) (π' i)) →
      IsKPInducedProduct hn hA K H c D ε B hB π ω P →
      IsKPInducedProduct hn hA K H c D ε B' hB' π' ω' P' →
      (Nonempty (P ≅ P') ↔ ω = ω' ∧ FactorsMatch r B B' π π')

end Langlands.KazhdanPatterson
