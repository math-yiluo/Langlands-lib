import Langlands.Endoscopy.CoTempered.ArthurSection
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral

/-! # Naturality at the regular point of an Arthur line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open Filter GenericIntertwining

universe g r

private theorem regular_eq {h k : ℂ → ℂ} (mh : Meromorphic h) (mk : Meromorphic k)
    (ah : AnalyticAt ℂ h 0) (ak : AnalyticAt ℂ k 0) {U : Set ℂ}
    (ho : IsOpen U) (hn : U.Nonempty) (he : Set.EqOn h k U) : h 0 = k 0 := by
  obtain ⟨s, hs⟩ := hn
  have hd : MeromorphicOn (h - k) Set.univ := mh.meromorphicOn.sub mk.meromorphicOn
  have hz : meromorphicOrderAt (h - k) s = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hs)] with z hz
    exact sub_eq_zero.mpr (he hz)
  have hz0 := hd.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ s) (Set.mem_univ 0) hz
  apply tendsto_nhds_unique_of_eventuallyEq (ah.continuousAt.continuousWithinAt (s := {0}ᶜ))
    ak.continuousAt.continuousWithinAt
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz0] with z heq
  exact sub_eq_zero.mp heq

/-- Transporting a section or pulling back the test functional gives the same
scalar integral on the convergence region, hence the same regular value. -/
theorem arthurSectionNaturality : ArthurSectionNaturalityStatement.{g,r} := by
  intro G _ _ _ _ V _ _ D Q C π σ e F F' hc hs h h' f g
  apply smoothBidual_injective_of_compact_cofinal
    (Plancherel.StandardIntertwining.compactCofinal hc) π hs
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  obtain ⟨a, ma, aa, ha, ia⟩ := h (D.map e f) g ℓ
  obtain ⟨b, mb, ab, hb, ib⟩ := h' f g (contragredientMap e.toIntertwiningMap ℓ)
  refine ha.symm.trans (Eq.trans ?_ hb)
  apply regular_eq ma mb aa ab C.isOpen C.nonempty
  intro z hz
  obtain ⟨A, hA, _, eA⟩ := ia z hz
  obtain ⟨B, hB, _, eB⟩ := ib z hz
  have hAB : A = B := by
    funext q
    induction q using Quotient.inductionOn with
    | _ u => exact (hA u).trans (hB u).symm
  rw [hAB] at eA
  exact eA.symm.trans eB

end Langlands.Endoscopy.CoTempered
