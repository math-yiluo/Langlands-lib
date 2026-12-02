import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentContragredient
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Contragredients in the multisegment classification -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- At fixed total degree, contragredient and central character inversion
for the two parametrizations of Theorem 7.5. -/
def KPMultisegmentContragredientAtRank
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ) : Prop :=
  let G := fun s : ℕ => (K s).pointwiseMul (determinantTwist H c)
  ∀ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
  d.IsPrecedenceOrdered →
  let DualOrdering := KPMultisegmentOrdering.{u, u} hn hA K H c D ε.inverse r
  let RealizesDual (d' : DualOrdering) : Prop :=
    d.multisegment.IsContragredient d'.multisegment ∧ d'.IsPrecedenceOrdered
  (∃ d' : DualOrdering, RealizesDual d') ∧
    ∀ (d' : DualOrdering), RealizesDual d' →
      ∀ ω : Subgroup.center (G r).Extension →* ℂˣ,
        (d.IsCompatible ω ↔ d'.IsCompatible ω⁻¹) ∧
        letI := (D r).topology
        letI := (D r).isTopologicalGroup
        (∀ Z : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε,
          d.IsZelevinskySocle ω Z → d'.IsZelevinskySocle ω⁻¹ Z.contragredient) ∧
        (∀ L : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε,
          d.IsLanglandsHead ω L → d'.IsLanglandsHead ω⁻¹ L.contragredient)

/-- The contragredient identities of Kaplan, Lapid and Zou, Theorem 7.5.
The multisegment of contragredient segments has a permitted enumeration
of the same degree. Its compatible characters are the inverses of those
of the original multisegment. In each classification the contragredient
realizes the constituent for the contragredient multisegment and the
inverse central character. -/
def KPMultisegmentContragredientStatement : Prop :=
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (r : ℕ),
      KPMultisegmentContragredientAtRank hn hA K H c D ε r

end Langlands.KazhdanPatterson
