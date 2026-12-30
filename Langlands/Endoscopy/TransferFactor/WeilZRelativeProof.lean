import Langlands.Endoscopy.TransferFactor.WeilZRelative
import Langlands.Endoscopy.TransferFactor.WeilZComparison
import Langlands.Endoscopy.TransferFactor.WeilInnerTransitivityProof

/-! # Relative factor laws for a fixed simultaneous z-extension -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

namespace ZTransferData

variable {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L L₁ : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {D₁ : StandardEndoscopicDatum L₁}
  {q : W →* (K ≃ₐ[F] K)}
  {G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
  {a₁ : AlgebraicFundamentalGroup.Choice F G₁} [IsAffineHom a₁.cover.X.hom]
  [LocallyOfFiniteType a₁.cover.X.hom]
  {z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁} {v : AbsoluteValue F ℝ}
  {h h' : affinePoints H₁ (CommAlgCat.of F F)} {g g' : affinePoints G' (CommAlgCat.of F F)}
  {x x' : affinePoints G₁' (CommAlgCat.of F F)} {r : ℂ}

/-- Every value at a matched pair is realized using the prescribed matching
lifts and a common cochain for the lifted inner twist. -/
theorem at_lifts (hr : z.IsRelativeFactorValue v h g h' g' r)
    (hx : z.IsImageLift h g x) (hx' : z.IsImageLift h' g' x') :
    IsInnerFormRelativeFactorValue D₁ q a₁ z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁
      z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose h x h' x' r := by
  obtain ⟨_, _, hg, hg', y', hy', hval⟩ := hr
  obtain ⟨y, hy, u, hu⟩ := hval.resolve_right (fun hzero => hzero.1 ⟨x, hx⟩)
  obtain ⟨c, b, U, l, m, hc, he⟩ := hu
  obtain ⟨_, _, ⟨_, _, ⟨k, k', _, _, hk, hk', _⟩, _⟩, _, _⟩ :=
    hc.deltaIIIOne.choose_spec
  have hyx := unique_lift z.extG' hg z.transfer hc.choice k hk hy.1 hx.1 hx.2
  have hyx' := unique_lift z.extG' hg' z.transfer hc.choice' k' hk' hy'.1 hx'.1 hx'.2
  subst y y'
  exact change_cochain (u := u) v z.transfer (regular_lift z.extG' hx.1 hg).1
    (regular_lift z.extG' hx'.1 hg').1 z.inner₁.choose_spec ⟨c, b, U, l, m, hc, he⟩

omit [CharZero F] [IsAffineHom G₁'.X.hom] in
/-- Without a matching lift of the first pair the relative value is zero,
regardless of the matching lift of the reference pair. -/
theorem zero_of_no_match (hr : z.IsRelativeFactorValue v h g h' g' r)
    (hm : ¬z.Matches h g) : r = 0 := by
  obtain ⟨_, _, _, _, _, _, hv⟩ := hr
  exact (hv.resolve_left (fun ⟨x, hx, _⟩ => hm ⟨x, hx⟩)).2

end ZTransferData

open ZTransferData

/-- Single-valuedness and the relative cocycle identity of LS §§3.7, 4.1, 4.4. -/
theorem zRelativeFactor : ZRelativeFactorStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W _ _ L L₁ D D₁ q G G' H G₁ G₁' H₁
    _ _ _ _ _ _ _ _ _ _ a₁ _ _ z v
  constructor
  · intro h h' g g' r s hr hs
    by_cases hm : z.Matches h g
    · obtain ⟨x, hx⟩ := hm
      obtain ⟨hg, hg', x', hx', -⟩ := hr.2.2
      exact innerFormRelativeFactorIndependenceCharZero F K W L₁.untwisted 1 D₁ q G₁ G₁' H₁ a₁
        z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose
        z.inner₁.choose z.transfer z.geometric₁ h h' x x' r s
        (regular_lift z.extG' hx.1 hg).1 (regular_lift z.extG' hx'.1 hg').1
        (at_lifts hr hx hx') (at_lifts hs hx hx')
    exact (zero_of_no_match hr hm).trans (zero_of_no_match hs hm).symm
  · intro h₁ h₂ h₃ g₁ g₂ g₃ r₁₂ r₂₃ r₁₃ hr₁₂ hr₂₃ hr₁₃
    by_cases hm : z.Matches h₁ g₁
    · obtain ⟨x₁, hx₁⟩ := hm
      -- Each reference pair supplies the matching lift for its index.
      obtain ⟨hg₁, hg₂, x₂, hx₂, -⟩ := hr₁₂.2.2
      obtain ⟨-, hg₃, x₃, hx₃, -⟩ := hr₂₃.2.2
      exact innerFormRelativeFactorTransitivityCharZero F K W L₁.untwisted 1 D₁ q G₁ G₁' H₁ a₁
        z.dsc z.dG₁ z.dH₁ z.ℓ₁ z.pair z.art z.jH₁ z.sG₁ z.sH₁ v z.ψ₁ z.inner₁.choose
        z.transfer z.geometric₁ h₁ h₂ h₃ x₁ x₂ x₃ r₁₂ r₂₃ r₁₃
        (regular_lift z.extG' hx₁.1 hg₁).1 (regular_lift z.extG' hx₂.1 hg₂).1
        (regular_lift z.extG' hx₃.1 hg₃).1
        (at_lifts hr₁₂ hx₁ hx₂) (at_lifts hr₂₃ hx₂ hx₃) (at_lifts hr₁₃ hx₁ hx₃)
    rw [zero_of_no_match hr₁₂ hm, zero_of_no_match hr₁₃ hm, zero_mul]

end Langlands.Endoscopy.TransferFactor.Weil
