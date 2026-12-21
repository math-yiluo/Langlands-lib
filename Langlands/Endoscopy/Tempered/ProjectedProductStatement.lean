import Langlands.Endoscopy.Tempered.OrderedBlocksStatement
import Langlands.Endoscopy.Generic.TableComparison

/-! # The ordered packet distribution on independently averaged tests -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory Generic Generic.ClassicalPacket

universe u v w i g r o a j b h z e G f t

namespace TablePlace

/-- Average independently on the two connected groups in their given order. -/
def projectPair {H J : Type h} [Group H] [TopologicalSpace H] [Group J] [TopologicalSpace J]
    (c : H ≃ₜ* H) (d : J ≃ₜ* J) (s : SchwartzBruhat (H × J)) :=
  outerAverage (productAut (.refl _) d) (outerAverage (productAut c (.refl _)) s)

/-- Identify the two connected groups with the open subgroup of the full product. -/
def factorChart (L R : Classification.LocalGroup.{g})
    {H J : Type h} [Group H] [TopologicalSpace H] [Group J] [TopologicalSpace J]
    (c : H ≃ₜ* connected L) (d : J ≃ₜ* connected R) : (H × J) ≃ₜ* connectedPair L R :=
  let p : (H × J) ≃ₜ* (connected L × connected R) :=
    { toMulEquiv := MulEquiv.prodCongr c.toMulEquiv d.toMulEquiv
      continuous_toFun := (c.continuous.comp continuous_fst).prodMk
        (d.continuous.comp continuous_snd)
      continuous_invFun := (c.symm.continuous.comp continuous_fst).prodMk
        (d.symm.continuous.comp continuous_snd) }
  p.trans (pairChart L R).symm

end TablePlace
open TablePlace

/-- The two normalized full packet sums give one trace per connected label on
independently averaged tests, including in the transfer coordinates. -/
def ProjectedProductStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.B.Presents P.x → P.x.G.Tempered P.x.ψ →
    ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
      [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F P.B.S P.pair.split.pos.param)
      (Y : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F P.B.S P.pair.split.neg.param),
      X.full X.w₀ = P.pair.posPacket → Y.full Y.w₀ = P.pair.negPacket →
    ∀ (A : ProductData X Y) (V : TableChart P.B X X.w₀) (N : TableChart P.B Y Y.w₀),
      let β := factorChart P.positiveGroup P.negativeGroup V.β N.β
      let σ := (A.characters X Y).weighted (X.μ.prod Y.μ) (fun _ => 1)
      (∀ s, let s' := projectPair V.c N.c s
            P.productForm (pairExtension P.positiveGroup P.negativeGroup β s') = σ s') ∧
      ∀ {U : Type f} {S : Space.{G,f} U} (T : Transfer.{G,f,t} S)
        (δ : T.target.G ≃ₜ* P.orderedPair),
        (∀ s : SchwartzBruhat T.target.G, ∃ p, T.target.eval p = (s : T.target.G → ℂ)) →
        (∀ s : SchwartzBruhat T.target.G, T.distribution T.target.μ s =
          P.productForm (pairExtension P.positiveGroup P.negativeGroup δ s)) →
        ∃ χ : SchwartzBruhat (X.G × Y.G) → T.Y,
          (∀ s y, T.target.eval (χ s) y = s (β.symm (δ y))) ∧
          ∀ s, let s' := projectPair V.c N.c s
               T.value (χ s') = σ s'

end Langlands.Endoscopy.Tempered
