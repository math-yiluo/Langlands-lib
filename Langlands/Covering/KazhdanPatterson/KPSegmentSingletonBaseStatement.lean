import Langlands.Covering.KazhdanPatterson.KPSegmentCommutation

/-! # A one-member segment inside a segment of length two or three

The base cases of the Lapid–Mínguez induction for a one-member segment inside a longer one,
stated for the Kazhdan–Patterson covers: `Z(Δ₁)` commutes with `Z(Δ₂)` when `Δ₂` has one member,
weakly equivalent to a member of `Δ₁`, and either `Δ₁` has two members or `Δ₁` has three members
and `Δ₂` is weakly equivalent to the middle one. -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Lapid and Mínguez, Lemma A.6 (for `Z`) and the case `Δ₁ = [-1, 1]_ρ`, `Δ₂ = [0, 0]_ρ` of the
proof of their Lemma A.7, for the Kazhdan–Patterson covers with parameter `c`; special cases of
Kaplan, Lapid and Zou, Proposition 7.4, for unlinked segments. Let `Δ₁` and `Δ₂` be cuspidal
segments, `Δ₂` of length one, whose member is weakly equivalent to the member `i` of `Δ₁`
(`Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass i`). If `Δ₁` has length two, or `Δ₁` has length three
and `i` is its middle position, then `KPSegmentsCommute … Δ₁ Δ₂`: all products of
representations `Z(Δ₁)_{ω₁}` and `Z(Δ₂)_{ω₂}` in the two orders at one central character are
irreducible and isomorphic. -/
def KPSegmentSingletonBaseStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    ∀ (D : ∀ s, LocalSplitData (projection
        ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA
        (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε)
      (i : Fin Δ₁.val.shape.length),
      Δ₂.val.length = 1 →
      Δ₂.memberWeakClass 0 = Δ₁.memberWeakClass i →
      (Δ₁.val.length = 2 ∨ (Δ₁.val.length = 3 ∧ i.val = 1)) →
      KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
        Δ₁ Δ₂

end Langlands.KazhdanPatterson
