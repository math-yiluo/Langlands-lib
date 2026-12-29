import Langlands.Endoscopy.TransferFactor.WeilZExtension
import Langlands.Endoscopy.TransferFactor.WeilInnerEquivalence

/-! # Equivalence of ordinary data with compatible simultaneous lifts -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The relative value is invariant under equivalence of data with compatible
lifted equivalences and transported dual identifications (LS §4.4). -/
def ZEquivalenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L L₁ : Generic.MatrixLGroup W)
    (D E : StandardEndoscopicDatum L) (D₁ E₁ : StandardEndoscopicDatum L₁)
    (q : W →* (K ≃ₐ[F] K)) (G G' H G₁ G₁' H₁ : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom G₁.X.hom] [IsAffineHom G₁'.X.hom] [IsAffineHom H₁.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType G₁.X.hom] [LocallyOfFiniteType H₁.X.hom]
    (a₁ : AlgebraicFundamentalGroup.Choice F G₁) [IsAffineHom a₁.cover.X.hom]
    [LocallyOfFiniteType a₁.cover.X.hom]
    (z : ZTransferData D D₁ q G G' H G₁ G₁' H₁ a₁)
    (w : ZTransferData E E₁ q G G' H G₁ G₁' H₁ a₁)
    (v : AbsoluteValue F ℝ) (x : ComplexGL L.n) (y : ComplexGL L₁.n),
    D.IsEquivalence E x → D₁.IsEquivalence E₁ y →
    (∃ t : L.group, t.val = (x, 1) ∧ (z.e t).val = (y, 1)) →
    w.p' = z.p' → w.pH = z.pH → w.ψ₁ = z.ψ₁ →
    w.dsc = z.dsc → w.dG₁ = z.dG₁ → w.dH₁ = z.dH₁ → HEq w.ℓ₁ z.ℓ₁ →
    w.pair = z.pair → w.art = z.art → HEq w.jH₁ (conjEmbedding y z.jH₁) →
    w.sG₁ = conjSection y z.sG₁ → w.sH₁ = conjSection y z.sH₁ →
    ∀ (h h' : affinePoints H₁ (CommAlgCat.of F F))
      (g g' : affinePoints G' (CommAlgCat.of F F)) (r s : ℂ),
      z.IsRelativeFactorValue v h g h' g' r →
      w.IsRelativeFactorValue v h g h' g' s → r = s

end Langlands.Endoscopy.TransferFactor.Weil
