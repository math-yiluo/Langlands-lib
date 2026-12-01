import Langlands.BushnellKutzko.SimpleStratumLabelStep
import Langlands.Representation.FiniteGeneralLinear.CuspidalClassCountBoundProof

/-! # Polynomial labels for finite cuspidal classes -/

noncomputable section

open Polynomial Langlands.Henniart.Numerical Langlands.FieldTheory Langlands.FiniteGeneralLinear

namespace Langlands.BushnellKutzko

universe uk uσ

/-- The cuspidal class bound gives an embedding into the polynomial labels over any field
isomorphic to the coefficient field. -/
theorem exists_cuspidalLabelEmbedding {k : Type uk} [Field k] [Finite k] {q n : ℕ}
    (hn : 0 < n) (hq : IsPrimePow q) (D : ℕ+) (hk : Nat.card k = q ^ (D : ℕ)) :
    Nonempty (CuspidalClass.{uk, uσ} n k ↪
      irreduciblePolynomialLabels n (polarExtensionField (labelFieldSize q) D)) := by
  obtain ⟨ι⟩ := SimpleStratumLabel.nonempty_ringEquiv_labelField hq D k hk
  let C := CuspidalClass.{uk, uσ} n k
  let L := irreduciblePolynomialLabels n k
  have h : ENat.card C ≤ ENat.card L := cuspidalClassCountBound k n hn
  have : Finite L := (irreduciblePolynomialLabels_finite n k).to_subtype
  have : Finite C := ENat.card_lt_top.mp (h.trans_lt ENat.card_lt_top_of_finite)
  let : Fintype C := Fintype.ofFinite C
  let : Fintype L := Fintype.ofFinite L
  obtain ⟨j⟩ : Nonempty (C ↪ L) := by
    apply Function.Embedding.nonempty_of_card_le
    have h' : (Fintype.card C : ℕ∞) ≤ Fintype.card L := by
      simpa only [ENat.card_eq_coe_fintype_card] using h
    exact_mod_cast h'
  refine ⟨j.trans ⟨fun p => ⟨p.val.map ι.toRingHom, ?_⟩, ?_⟩⟩
  · obtain ⟨hm, hi, hd, hx⟩ := mem_irreduciblePolynomialLabels_iff.mp p.property
    rw [← hd]
    exact SimpleStratumLabel.map_mem_irreduciblePolynomialLabels ι hm hi hx
  · intro p p' h
    apply Subtype.ext
    exact Polynomial.map_injective ι.toRingHom ι.injective (congrArg Subtype.val h)

end Langlands.BushnellKutzko
