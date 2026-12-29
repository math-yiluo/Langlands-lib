import Langlands.Global.GeneralLinearResidualDatumImageCocycle

/-! # A single transposition criterion for the ordered Speh shape -/
noncomputable section
open NumberField Filter
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open GeneralLinearGroupPoints GroupScheme.GeneralLinear
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1}
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)
local notation "Ad" => AdelicGroupPoints F (groupScheme (Fin (a + 1)) (CommRingCat.of F))

namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {hc : C.HasCorootChart}
    {w : Equiv.Perm (Fin b)} {i j : Fin b}

/-- Transport a minus sign on an image back to the original vector. -/
theorem IsSlotImage.swap_of_conjugate {v u : Ad → ℂ} {z : Z}
    (h : C.IsSlotImage hc w v z u) (he : z i = z j)
    (hs : C.IsSlotImage hc (Equiv.swap (w i) (w j)) u (z ∘ w.symm) (-u)) :
    C.IsSlotImage hc (Equiv.swap i j) v z (-v) := by
  have ht := h.comp hs
  rw [← Equiv.mul_swap_eq_swap_mul w i j] at ht
  have htr : z ∘ (w * Equiv.swap i j).symm = z ∘ w.symm :=
    funext fun k => Equiv.apply_swap_eq_self he (w.symm k)
  have hi := h.inv.neg
  rw [← htr] at hi
  simpa only [inv_mul_cancel_left] using ht.comp hi

theorem HasUnitaryValues.neg_mul_swap {φ : AdelicGL F (a + 1) → ℂ} {g : Fin C.l → Z → ℂ}
    (h : C.HasUnitaryValues φ g) (hw : w ∈ C.weylSlots hc) {z : Z} (he : z i = z j)
    (hs : C.IsSlotImage hc (Equiv.swap i j) (φ ∘ adelicHomeomorph F (a + 1)) z
      (-(φ ∘ adelicHomeomorph F (a + 1)))) :
    g (C.indexOfSlot hc (w * Equiv.swap i j)) z = -g (C.indexOfSlot hc w) z := by
  obtain ⟨u, hu⟩ := C.exists_slotImage hc hw hs.2.2.1 hs.2.1
  have htr : z ∘ (Equiv.swap i j).symm = z := funext (Equiv.apply_swap_eq_self he)
  apply h.neg_of_images hu.2
  exact (hs.comp (t := w) (by rw [htr]; exact hu.neg)).2

private theorem exists_move_pair {k l : Fin b} (hkl : k ≠ l) (hij : i ≠ j) :
    ∃ w : W, w k = i ∧ w l = j := by
  let t := Equiv.swap k i
  have hk : t k = i := Equiv.swap_apply_left _ _
  have hl : i ≠ t l := by rw [← hk]; exact t.injective.ne hkl
  exact ⟨Equiv.swap (t l) j * t,
    by rw [Equiv.Perm.mul_apply, hk, Equiv.swap_apply_of_ne_of_ne hl hij],
    Equiv.swap_apply_left _ _⟩

variable (C hc) in
/-- At imaginary parameters near zero where the transported coordinates
`i` and `j` agree, the transposition of those two positions acts by minus
one on a transported copy of the given section for each Weyl slot. -/
def HasSwapSign (φ : AdelicGL F (a + 1) → ℂ) (i j : Fin b) : Prop :=
  ∀ w ∈ C.weylSlots hc, ∀ᶠ z in 𝓝 (0 : Z),
    (∀ k, (z k).re = 0) → z (w.symm i) = z (w.symm j) →
    ∃ u, C.IsSlotImage hc w (φ ∘ adelicHomeomorph F (a + 1)) z u ∧
      C.IsSlotImage hc (Equiv.swap i j) u (z ∘ w.symm) (-u)

variable {φ : AdelicGL F (a + 1) → ℂ}

theorem HasSwapSign.unitarySigns {α : Type*} (L : Fin b → α) {g : Fin C.l → Z → ℂ}
    (h : C.HasSwapSign hc φ i j) (hij : i ≠ j) (hdim : ∀ k l, d k = d l)
    (hg : C.HasUnitaryValues φ g) : C.HasUnitarySigns hc g L := by
  intro p hp w hw
  obtain ⟨t, h₁, h₂⟩ := exists_move_pair (mem_dominantPairs.mp hp).1.ne hij
  have ht : t ∈ C.weylSlots hc := (C.mem_weylSlots_iff hc _).mpr fun k => hdim _ k
  filter_upwards [h t ht] with z hz
  intro him he
  obtain ⟨u,hu,hs⟩ := hz him (by simpa only [← h₁, ← h₂, Equiv.symm_apply_apply] using he)
  exact hg.neg_mul_swap hw he (hu.swap_of_conjugate he (by rw [h₁,h₂]; exact hs))

end DatumGramContour

open DatumGramContour

/-- One fixed pair of distinct positions suffices, for example the first
two positions. The continuation and all other sign relations follow. -/
theorem HasDatumPacketEvaluation.speh_of_swap_sign [CompactSpace (AdeleQuotient F)]
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ} {s : Z}
    (H : HasDatumPacketEvaluation d hd S φ s) (hr : Antitone (fun k => (s k).re))
    {i j : Fin b} (hij : i ≠ j)
    (hs : ∀ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart), C.HasSwapSign hc φ i j) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  have hb : 1 < b := by omega
  have hdim := H.equalRanks
  apply H.speh_of_unitary_signs hb hr
  intro hb' C hc
  obtain ⟨hS,hφ,_⟩ := H
  obtain ⟨g,R,hg,ha⟩ := (((cuspidalPairGrowth F).orderedPairs hS).initial C hb' hc hS hφ).chamber hS hφ
  exact ⟨g,R,hg,(hs C hc).unitarySigns _ hij hdim (ha.unitaryValues hb' hg.1)⟩

end Langlands.Global.GeneralLinearResidual
