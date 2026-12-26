import Langlands.Endoscopy.CoTempered.OrderedExtension
import Langlands.Endoscopy.CoTempered.OrderedMatchingProof

/-! # From full rational matching to the cycle trace equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable.Transfers HarmonicAnalysis
open SimultaneousTransfer LocalGroup.OrderedOrbits OrderedProduct OrderedResidual LeviIndex
open OrderedNormalization OrderedCycles Tempered
attribute [local instance high] LocalGroup.conjugation
open scoped Classical
universe u t v k i g r o a d

namespace OrderedExtension

private theorem same_label {H : LocalGroup.{g}} {x y : H.Irr.{g,r}}
    (e : (H.model x).representation.Equiv (H.model y).representation) : x = y := by
  obtain ⟨hx, ha⟩ := x.val.exists_eq.choose_spec
  obtain ⟨hy, hb⟩ := y.val.exists_eq.choose_spec
  exact Subtype.ext (ha.symm.trans
    (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hx hy).mpr ⟨e⟩).trans hb))

set_option maxHeartbeats 1150000 in
private theorem same_full {ι : Type} [Fintype ι] {Y : ι → LocalGroup.{g}} {H P N : LocalGroup.{g}}
    [SecondCountableTopology H.X] [SecondCountableTopology P.X] [SecondCountableTopology N.X]
    (β : H.X ≃ₜ* (∀ j, (Y j).X)) (F : ∀ j, Family.{g,r,o} (Y j))
    (L M : Family.{g,r,o} H) (hL : Realizes β F L) (hM : Realizes β F M)
    (A : Family.{g,r,o} P) (Z : Family.{g,r,o} N) : L.full A Z = M.full A Z := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨m, hm⟩ := hM
  unfold Family.full
  apply Fintype.sum_equiv (l.trans m.symm)
  intro j
  change L.weight j • _ = M.weight (m.symm (l j)) • _
  obtain ⟨hw, ⟨h⟩⟩ := hl j
  have hk := hm (m.symm (l j))
  rw [m.apply_symm_apply] at hk
  obtain ⟨hw', ⟨h'⟩⟩ := hk
  have eq : L.label j = M.label (m.symm (l j)) := same_label (h.trans h'.symm)
  simp only [Equiv.trans_apply, eq, hw, hw']

end OrderedExtension

set_option maxHeartbeats 3700000 in
/-- Apply the full normalization after changing the realization and the slice representatives. -/
theorem orderedExtension : OrderedExtensionStatement.{u,t,v,k,i,g,r,o,a,d} := by
  refine ⟨fun β F L M => OrderedExtension.same_full β F L M, ?_⟩
  intro horb ho hm W _ _ K B D R x p θ P w c s Y F _ _ _ _ _ X V m Q C hc T hn
  obtain ⟨h₁, h₂, X', V', n, src, tgt, M, hM, hnorm, e₀, he₀, hchart⟩ := hn
  let := T.β.toHomeomorph.secondCountableTopology
  refine ⟨h₁, h₂, ?_⟩
  intro L hL e he _ _ _ φ h hs u v hu hv hδ
  have ee : e = e₀ := by
    apply Homeomorph.ext
    intro z
    funext j
    obtain ⟨⟨i,l⟩, rfl⟩ := c.pos.surjective j
    exact (he z i l).trans (he₀ z i l).symm
  subst e₀
  obtain ⟨u', v', hu', hv', charts⟩ := hchart φ h hs
  rw [OrderedExtension.same_full T.β T.F L M hL hM]
  apply hnorm φ h hs
  apply orderedMatching ho hm m n T.O T.E u' v' _ _ _ charts
  intro δ
  obtain ⟨f, g, hf, hg, hfg⟩ := hδ δ
  refine ⟨f, g, ?_, ?_, hfg⟩
  · intro z
    rw [hf]
    apply mul_left_cancel₀ (C.classes.scale δ).ne_zero
    exact (((horb C.classes (hu z) (hv 1)).1 δ).1).symm.trans
      (((horb C.classes (hu' z) (hv 1)).1 δ).1)
  intro z
  rw [hg]
  apply mul_left_cancel₀ (C.classes.scale δ).ne_zero
  exact (((horb C.classes (hu 1) (hv z)).1 δ).2).symm.trans
    (((horb C.classes (hu 1) (hv' z)).1 δ).2)

end Langlands.Endoscopy.CoTempered
