import Langlands.BaseChange.Unitary.SimilitudeBorelParameter
import Langlands.BaseChange.Unitary.SimilitudeIwahoriFactorization

/-! # The two Borel factorizations of the Iwahori subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

theorem iwahori_factor_lower_first {g : C.G} (hg : g ∈ C.iwahori) :
    ∃ l ∈ C.iwahori ⊓ C.oppositeRadical, ∃ t ∈ C.iwahori ⊓ C.T, ∃ u ∈ C.iwahori ⊓ C.N,
      g = l * t * u := by
  simpa only [C.standardOppositeRadical_borelShape, C.standardLevi_borelShape,
    C.standardRadical_borelShape] using C.iwahori_factor C.borelShape hg

theorem iwahori_factor_upper_first {g : C.G} (hg : g ∈ C.iwahori) :
    ∃ u ∈ C.iwahori ⊓ C.N, ∃ t ∈ C.iwahori ⊓ C.T, ∃ l ∈ C.iwahori ⊓ C.oppositeRadical,
      g = u * t * l := by
  obtain ⟨l, hl, t, ht, u, hu, he⟩ := C.iwahori_factor_lower_first (inv_mem hg)
  refine ⟨u⁻¹, inv_mem hu, t⁻¹, inv_mem ht, l⁻¹, inv_mem hl, ?_⟩
  simpa only [inv_inv, mul_inv_rev, mul_assoc] using congrArg Inv.inv he

end Langlands.BaseChange.Unitary.SimilitudeModel
