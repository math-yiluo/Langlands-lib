import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Irreducibility of products of pairwise weakly unlinked segments -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

/-- **Products of pairwise weakly unlinked segments are irreducible** (the step of the proof of
Kaplan, Lapid and Zou, Theorem 7.5, carried out as in Lapid–Mínguez, Lemma A.7, and
Mínguez–Sécherre, Corollaire 7.32 and Théorème 5.2). For the Kazhdan–Patterson covers `G s` of
`GL_s(F)` attached to the Hilbert pairing `H` (or its inverse) and a determinant twist exponent
`c`, let `d` be an ordering of a multisegment of degree `r` whose segments are pairwise not weakly
linked. Then every ordered product `(Z(Δ₁) × ⋯ × Z(Δₖ))_ω` along `d`
(`KPMultisegmentOrdering.IsSocleProduct`) and every ordered product `(L(Δ₁) × ⋯ × L(Δₖ))_ω`
along `d` (`KPMultisegmentOrdering.IsCosocleProduct`) is irreducible. -/
def KPUnlinkedProductIrreducibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r),
      (∀ i j, i ≠ j → ¬ KPCuspidalSegment.IsWeaklyLinked (d.segments i) (d.segments j)) →
      ∀ (ω : Subgroup.center (G r).Extension →* ℂˣ)
        (P : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε),
        (d.IsSocleProduct ω P ∨ d.IsCosocleProduct ω P) →
        letI := (D r).topology
        P.obj.IsIrreducible

end Langlands.KazhdanPatterson
