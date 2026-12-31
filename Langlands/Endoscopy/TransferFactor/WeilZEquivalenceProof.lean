import Langlands.Endoscopy.TransferFactor.WeilZEquivalence
import Langlands.Endoscopy.TransferFactor.WeilZRegular
import Langlands.Endoscopy.TransferFactor.WeilZRelativeProof
import Langlands.Endoscopy.TransferFactor.WeilInnerEquivalenceProof

/-! # Transport by a lifted equivalence of ordinary data -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

open ZTransferData

/-- Transport a predicate on the lattice map and the dual embedding across
equalities of the pinnings indexing their types. -/
private theorem transport_pinnings {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {g g' : GaloisPinningData F K G} {h h' : GaloisPinningData F K H} {n : ℕ}
    {f : cocharacterLattice h.toSplitPinning.torus →+ cocharacterLattice g.toSplitPinning.torus}
    {f' : cocharacterLattice h'.toSplitPinning.torus →+ cocharacterLattice g'.toSplitPinning.torus}
    {j : PinnedDualTorus h →* ComplexGL n} {j' : PinnedDualTorus h' →* ComplexGL n}
    (hg : g = g') (hh : h = h') (hf : HEq f f') (hj : HEq j j')
    (P : ∀ (a : GaloisPinningData F K G) (b : GaloisPinningData F K H),
      (cocharacterLattice b.toSplitPinning.torus →+ cocharacterLattice a.toSplitPinning.torus) →
      (PinnedDualTorus b →* ComplexGL n) → Prop) :
    P g h f j ↔ P g' h' f' j' := by
  subst g' h'
  rw [eq_of_heq hf, eq_of_heq hj]

/-- LS §4.4 for compatible lifted equivalences. -/
theorem zEquivalence : ZEquivalenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W _ _ L L₁ D E D₁ E₁ q G G' H G₁ G₁' H₁
    _ _ _ _ _ _ _ _ _ _ a₁ _ _ z w v x y _ hy _ hp _ hψ hsc hG hH hℓ
    hpair hart hj hsG hsH h h' g g' r s hr hs
  have lift (a : affinePoints H₁ (CommAlgCat.of F F)) (b : affinePoints G' (CommAlgCat.of F F))
      (t : affinePoints G₁' (CommAlgCat.of F F)) : w.IsImageLift a b t ↔ z.IsImageLift a b t := by
    unfold IsImageLift
    rw [hp, hψ]
    exact and_congr Iff.rfl (transport_pinnings hG hH hℓ hj
      (fun dG dH ℓ _ => IsImage dG dH ℓ z.ψ₁ a t))
  by_cases hm : z.Matches h g
  · obtain ⟨t, ht⟩ := hm
    obtain ⟨t', ht', _⟩ := hr.2.2.2.2
    have hv := at_lifts hs ((lift _ _ _).mpr ht) ((lift _ _ _).mpr ht')
    -- The upstairs comparison allows any second cochain witnessing the value.
    generalize w.inner₁.choose = u at hv
    rw [hψ, hsc, hpair, hart, hsG, hsH] at hv
    have hv' := (transport_pinnings hG hH hℓ hj (fun dG dH ℓ j =>
      IsInnerFormRelativeFactorValue E₁ q a₁ z.dsc dG dH ℓ z.pair z.art j
        (conjSection y z.sG₁) (conjSection y z.sH₁) v z.ψ₁ u h t h' t' s)).mp hv
    exact innerFormRelativeFactorEquivalenceCharZero F K W L₁.untwisted 1 D₁ E₁ q
      G₁ G₁' H₁ a₁ z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ v y z.ψ₁
      z.inner₁.choose u hy z.transfer z.geometric₁ h h' t t' r s
      (regular_lift z.extG' ht.1 hr.2.2.1).1 (regular_lift z.extG' ht'.1 hr.2.2.2.1).1
      (at_lifts hr ht ht') hv'
  have hn : ¬w.Matches h g := by
    rintro ⟨t, ht⟩
    exact hm ⟨t, (lift _ _ _).mp ht⟩
  exact (zero_of_no_match hr hm).trans (zero_of_no_match hs hn).symm

end Langlands.Endoscopy.TransferFactor.Weil
