import Langlands.Endoscopy.TransferFactor.WeilZPointEquivalence
import Langlands.Endoscopy.TransferFactor.WeilPointEquivalenceProof
import Langlands.Endoscopy.TransferFactor.WeilZRelativeProof

/-! # Endoscopic point transport and matching lifts -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

open PointTransport ZTransferData

/-- Changing the endoscopic inclusion preserves the image relation in both directions. -/
private theorem image_iff {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G G' H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H} {dJ : GaloisPinningData F K J}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {m : cocharacterLattice dJ.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {n : ℕ} {jH : PinnedDualTorus dH →* ComplexGL n} {jJ : PinnedDualTorus dJ →* ComplexGL n}
    {x : ComplexGL n} {α : H ≅ J} (ht : IsPointTransport dG dH dJ ℓ m jH jJ x α)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (h : affinePoints H (CommAlgCat.of F F)) (g : affinePoints G' (CommAlgCat.of F F)) :
    IsImage dG dJ m ψ (affinePointsTarget H α.hom (CommAlgCat.of F F) h) g ↔
      IsImage dG dH ℓ ψ h g := by
  constructor
  · rintro ⟨T, S, i, j, f, a, z, hd, hp, hg⟩
    exact ⟨T, S, i, j ≫ α.inv, f, a, z, (admissible ht j i f).mp hd, pull_point α hp, hg⟩
  · rintro ⟨T, S, i, j, f, a, z, hd, hp, hg⟩
    refine ⟨T, S, i, j ≫ α.hom, f, a, z, (admissible ht _ i f).mpr ?_, ?_, hg⟩
    · rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rw [affinePointsTarget_comp, hp]

/-- Identify the target pinning before comparing maps into its cocharacter lattice. -/
private theorem identify_map {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
    {g g' : GaloisPinningData F K G} {j : GaloisPinningData F K J}
    {f : cocharacterLattice j.toSplitPinning.torus →+ cocharacterLattice g.toSplitPinning.torus}
    {f' : cocharacterLattice j.toSplitPinning.torus →+ cocharacterLattice g'.toSplitPinning.torus}
    (hg : g = g') (hf : HEq f f')
    (P : ∀ d : GaloisPinningData F K G,
      (cocharacterLattice j.toSplitPinning.torus →+ cocharacterLattice d.toSplitPinning.torus) → Prop) :
    P g f ↔ P g' f' := by
  subst g'
  rw [eq_of_heq hf]

/-- The two image comparisons and equality for the prescription of §4.4. -/
theorem zPointEquivalence : ZPointEquivalenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W _ _ L L₁ D E D₁ E₁ q G G' H J G₁ G₁' H₁ J₁
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ a₁ _ _ z w v x y α β m m₁ _ hy _ hp hpH hψ hsc hG hG₁
    hℓ hℓ₁ ht ht₁ hpair hart hsG hsH
  let b := affinePointsTarget H₁ β.hom (CommAlgCat.of F F)
  have lift (a : affinePoints H₁ (CommAlgCat.of F F)) (g : affinePoints G' (CommAlgCat.of F F))
      (t : affinePoints G₁' (CommAlgCat.of F F)) : w.IsImageLift (b a) g t ↔ z.IsImageLift a g t := by
    unfold IsImageLift
    rw [hp, hψ]
    exact and_congr Iff.rfl ((identify_map (j := w.dH₁) hG₁ hℓ₁
      (fun d ℓ => IsImage d w.dH₁ ℓ z.ψ₁ (b a) t)).trans (image_iff ht₁ _ _ _))
  refine ⟨?_, lift, ?_⟩
  · intro a
    unfold IsStronglyGRegular
    apply exists_congr
    intro g
    apply and_congr Iff.rfl
    rw [← affinePointsTarget_comp, hpH, affinePointsTarget_comp]
    exact (identify_map (j := w.dH) hG hℓ (fun d ℓ => IsImage d w.dH ℓ (MulEquiv.refl _)
      (affinePointsTarget H α.hom _ (affinePointsTarget H₁ z.pH _ a)) g)).trans (image_iff ht _ _ _)
  intro h h' g g' r s hr hs
  by_cases hm : z.Matches h g
  · obtain ⟨t, hmatch⟩ := hm
    -- The first evaluation supplies a matching lift for the reference pair.
    obtain ⟨hg, hg', t', ht', -⟩ := hr.2.2
    have hv := at_lifts hs ((lift _ _ _).mpr hmatch) ((lift _ _ _).mpr ht')
    -- Identify the lifted twists while keeping the cochain chosen for `w`.
    rw (occs := .pos [1]) [hψ] at hv
    rw [hsc, hpair, hart, hsG, hsH] at hv
    have hv' := (identify_map (j := w.dH₁) hG₁ hℓ₁ (fun d ℓ =>
      IsInnerFormRelativeFactorValue E₁ q a₁ z.dsc d w.dH₁ ℓ z.pair z.art w.jH₁
        (conjSection y z.sG₁) (conjSection y z.sH₁) v z.ψ₁ w.inner₁.choose (b h) t (b h') t' s)).mp hv
    exact (pointEquivalence F K W L₁ D₁ E₁ q G₁ H₁ J₁ a₁ z.dsc z.dG₁ z.dH₁ w.dH₁ z.ℓ₁ m₁
      z.pair z.art z.jH₁ w.jH₁ z.sG₁ z.sH₁ v y β hy ht₁ z.transfer).2 G₁' z.ψ₁
      z.inner₁.choose w.inner₁.choose z.geometric₁ h h' t t' r s
      (regular_lift z.extG' hmatch.1 hg).1 (regular_lift z.extG' ht'.1 hg').1
      (at_lifts hr hmatch ht') hv'
  have hn : ¬w.Matches (b h) g := by
    rintro ⟨t, hmatch⟩
    exact hm ⟨t, (lift _ _ _).mp hmatch⟩
  exact (zero_of_no_match hr hm).trans (zero_of_no_match hs hn).symm

end Langlands.Endoscopy.TransferFactor.Weil
