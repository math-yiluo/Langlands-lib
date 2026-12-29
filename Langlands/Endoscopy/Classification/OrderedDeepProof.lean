import Langlands.Endoscopy.Classification.OrderedDeep
import Langlands.Endoscopy.Tempered.CosetRestrictionProof
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof

/-! # Traces of compact averages on ordered lifts -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis Filter BaseChange
open scoped Classical
universe u v w i g r o a

namespace LocalGroup.Cut

private theorem deep_trace (hd : Jacquet.DeepTranslateStatement.{g,g,r,r})
    {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H)
    (π : L.Irr.{g,r}) (hπ : IsAdmissible (C.jacquet π).representation)
    {b : Subgroup.center C.M} {f : SchwartzBruhat C.M} (T : C.Level b f) :
    ∀ᶠ n in atTop, L.theta π (C.deep T n) =
      C.leviTrace (C.jacquet π) hπ (GroupAction.leftTests (b.val ^ n) f) := by
  let := C.lc
  let := C.na
  let := C.lcM
  let := C.haarM
  let ρ := (model L H π).representation
  have ha : IsAdmissible ρ :=
    Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup (L.model π) π.property H
  let q := Jacquet.Localization.mk ρ C.U 1
  have hq : LinearMap.ker q = Jacquet.relations ρ C.U :=
    (Jacquet.Localization.ker_mk ρ C.U 1).trans (Jacquet.Localization.relations_one ρ C.U)
  have h := hd (measure L H) C.dm T ρ ha (C.jacquet π).representation hπ q 1 1
    (Jacquet.Localization.mk_surjective ρ C.U 1) hq (fun _ _ => rfl) (fun _ => rfl)
  filter_upwards [h] with n hn
  have he := Tempered.cosetRestriction H.toSubgroup H.isOpen L.haar (measure L H) rfl
    (L.model π).representation π.property ha 1 1 (T.lift (measure L H) C.dm n)
  rw [map_one, show (1 : Module.End ℂ (L.model π)) ∘ₗ 1 = 1 from rfl] at he
  rw [twistedDistribution_one] at he
  simp only [Tempered.cosetTest, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Hecke.TestFunction.leftTranslate_one] at he
  rw [twistedDistribution_one] at hn
  exact he.trans hn

end LocalGroup.Cut

namespace PacketTable.Transfers

private theorem left_tensor {G H : Type g} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (x : G) (y : H) (n : ℕ) (f : SchwartzBruhat G) (h : SchwartzBruhat H) :
    GroupAction.leftTests ((x,y) ^ n) (f.tensor h) =
      (GroupAction.leftTests (x ^ n) f).tensor (GroupAction.leftTests (y ^ n) h) := by
  ext z
  change f (((x,y) ^ n)⁻¹ * z).1 * h (((x,y) ^ n)⁻¹ * z).2 =
      f ((x ^ n)⁻¹ * z.1) * h ((y ^ n)⁻¹ * z.2)
  simp

set_option maxHeartbeats 800000 in
theorem orderedDeep : OrderedDeepStatement.{u,v,w,i,g,r,o,a} := by
  intro hd
  refine ⟨LocalGroup.Cut.deep_trace hd, ?_⟩
  intro W _ _ K B D x s Y p L hl
  constructor
  · intro h hh π
    obtain ⟨T, ht⟩ := hl.1 h hh
    filter_upwards [ht, LocalGroup.Cut.deep_trace hd _ π (Y.ambient.admissible p π) T]
      with n hn hπ
    rw [hn, hπ]
    simp only [LocalGroup.Cuts.levi, Finsupp.linearCombination_single, one_smul]
  · intro z k π σ
    let j := Y.rows.target p z
    obtain ⟨b, c, he, m, f, h, T, U, hk, ht⟩ := hl.2 z k
    have hp := eventually_all.mpr (fun l =>
      LocalGroup.Cut.deep_trace hd _ π (Y.pos.admissible j.1 π) (T l))
    have hn := eventually_all.mpr (fun l =>
      LocalGroup.Cut.deep_trace hd _ σ (Y.neg.admissible j.2 σ) (U l))
    filter_upwards [ht, hp, hn] with n ht' hp' hn'
    rw [ht', map_smul, smul_eq_mul, hk, he, map_sum, map_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [left_tensor, Distribution.tensor_apply_tensor, hp' l, hn' l]
    simp only [OrderedCuts.jacquetPair, LocalGroup.Cuts.levi,
      Finsupp.linearCombination_single, one_smul, Distribution.tensor_apply_tensor]
    rfl

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
