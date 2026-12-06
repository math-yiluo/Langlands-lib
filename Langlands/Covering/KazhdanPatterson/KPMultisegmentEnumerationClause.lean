import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductIndependence
import Langlands.Covering.KazhdanPatterson.KPSegmentWeakLinkOrientation
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHilbertFamily

/-! # Enumeration independence of ordered segment products for the Hilbert-pairing family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

include hH hψ in
/-- For the Hilbert-pairing family, assuming associativity, induction along one block,
commutation of irreducible products and Proposition 7.4 of Kaplan, Lapid and Zou, the ordered
products of the representations `Z(Δᵢ)`, and those of the representations `L(Δᵢ)`, along two
allowed enumerations of the same segments are isomorphic for every central character `ω`. -/
theorem KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (hd : d.IsPrecedenceOrdered) (hd' : d'.IsPrecedenceOrdered)
    (hsame : d.multisegment.SameSegments d'.multisegment) :
    (∀ P P' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
      d.IsSocleProduct ω P → d'.IsSocleProduct ω P' → Nonempty (P ≅ P')) ∧
    (∀ Q Q' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε,
      d.IsCosocleProduct ω Q → d'.IsCosocleProduct ω Q' → Nonempty (Q ≅ Q')) :=
  KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    hassoc hone hcomm htwo
    (kpWeakLinkOrientation_of_unique
      (kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε))
    d d' ω hd hd' hsame

end Langlands.KazhdanPatterson
