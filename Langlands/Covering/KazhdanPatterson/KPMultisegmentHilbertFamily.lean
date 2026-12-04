import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPMultisegmentFixedOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWeakLabels
import Langlands.Covering.KazhdanPatterson.KPSegmentAlignment

/-! # Multisegment compatibility for the Hilbert-pairing family of covers -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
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
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s) (determinantTwist H c))

include hH hψ in
/-- Every block shape of positive rank has a comparison of the block Levi cocycle with the
ambient cocycle whose cochain is identically one. -/
theorem kpHilbertFamily_blockComparison {s : ℕ} (hs : 0 < s) (B : BlockShape s) :
    ∃ m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => Kₕ (B.size i)) H c) (Gₕ s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1 :=
  ⟨kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs B, fun _ => rfl⟩

include hH hψ in
/-- For the Hilbert-pairing family, every irreducible genuine representation of positive rank
has at most one positive reducibility exponent. -/
theorem kpHilbertFamily_reducibilityExponentUnique :
    KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
  kpReducibilityExponentUnique_of_leviComparison (kpHilbertPairing_skew hζ H hH)
    (kpHilbertPairing_radical hζ H hH) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)
    fun r hr => ⟨kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ (Nat.add_pos_left hr r) _⟩

include hH hψ in
/-- For the Hilbert-pairing family, cuspidal segments of the same rank with weakly equivalent
bases have the same reducibility exponent. -/
theorem kpHilbertFamily_exponent_eq (Δ Δ' : KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε)
    (hr : Δ.val.rank = Δ'.val.rank) (hw : Δ.IsBaseWeaklyEquivalent Δ' hr) :
    Δ.val.exponent = Δ'.val.exponent :=
  KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent
    (kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε) Δ Δ' hr hw

include hH hψ in
/-- For the Hilbert-pairing family, every genuine multisegment has an enumeration in which no
segment weakly precedes a later one. -/
theorem KPMultisegment.exists_precedenceOrdered_hilbertFamily
    (m : KPMultisegment.{u, u} hn hA Kₕ H c D ε) :
    ∃ d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε m.degree,
      d.multisegment = m ∧ d.IsPrecedenceOrdered :=
  KPMultisegment.exists_precedenceOrdered_of_exponent_invariant
    (kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε) m

include hH hψ in
/-- For the Hilbert-pairing family, an enumeration of positive degree has a compatible central
character. -/
theorem KPMultisegmentOrdering.exists_isCompatible_hilbertFamily {r : ℕ} (hr : 0 < r)
    (d : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r) :
    ∃ ω : Subgroup.center (Gₕ r).Extension →* ℂˣ, d.IsCompatible ω :=
  d.exists_isCompatible_of_comparison (d.length_pos_of_degree_pos hr)
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.cuspidalShape)
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ)

include hH hψ in
/-- For the Hilbert-pairing family, enumerations of positive degree of weakly equivalent
multisegments have the same compatible central characters. -/
theorem KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily {r : ℕ}
    (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (h : d.multisegment.IsWeaklyEquivalent d'.multisegment)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) :
    d.IsCompatible ω ↔ d'.IsCompatible ω := by
  have compare (q : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r) (hq : 0 < q.length) :=
    q.isCompatible_iff_scalarProduct hq
      (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr q.cuspidalShape) (fun _ => rfl)
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) ω
  obtain ⟨b, hb⟩ := exists_scalar_abs_lt_one (F := F)
  have hscalar : d.multisegment.scalarProduct = d'.multisegment.scalarProduct :=
    funext fun a => KPMultisegment.scalarProduct_eq_of_weakEquivalence
      (kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε) a b hb h
  refine (compare d (d.length_pos_of_degree_pos hr)).trans
    (Iff.trans ?_ (compare d' (d'.length_pos_of_degree_pos hr)).symm)
  rw [hscalar]

include hH hψ in
/-- For the Hilbert-pairing family, compatible central characters of enumerations of positive
degree of weakly equivalent multisegments differ by a determinant twist of order dividing `n`. -/
theorem KPMultisegmentOrdering.exists_detTwist_of_weakEquivalence_hilbertFamily {r : ℕ}
    (hr : 0 < r) (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (h : d.multisegment.IsWeaklyEquivalent d'.multisegment)
    {ω ω' : Subgroup.center (Gₕ r).Extension →* ℂˣ} (hω : d.IsCompatible ω)
    (hω' : d'.IsCompatible ω') :
    ∃ χ : Fˣ →* ℂˣ, (∀ a, χ a ^ n = 1) ∧
      kpDeterminantTwistedCentralCharacter
        (K := fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) (H := H) (c := c) (r := r)
        ω χ = ω' :=
  d.exists_detTwist_of_isCompatible (d.length_pos_of_degree_pos hr)
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.cuspidalShape) (fun _ => rfl)
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hω
    ((KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H hH hn hA c
      hc ψ hψ D ε hr d d' h ω').mpr hω')

end Langlands.KazhdanPatterson
