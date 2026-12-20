import Langlands.Endoscopy.CoTempered.MixedSign

/-! # The restricted mixed sign comparison for the smaller packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t v w i g r o a l

/-- The quotient of the two inverse gamma products is the product of the individual
transitions, with the original gamma factors in the numerator. -/
private theorem MixedSign.Operators.transition
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {lift : Option (QuadraticWeilLift F E)} {ψ : AdditiveCharacter F E} {μ : HaarMeasure F E}
    {n : ℕ} {d : Fin n → ℕ}
    {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)} {k : Fin n} {β : ℂ}
    (O : MixedSign.Operators.{u,l} lift ψ μ X k β)
    (h : MixedTransitionStatement.{u,l,l,l}) (hβ : β ≠ 0) :
    ExtendsAtZero (MixedCross.transition lift ψ μ X k) (MixedCross.sign lift X / β) := by
  have he := (h O.seq _ _ _ _ _ O.compare hβ O.regular).1
  unfold MixedCross.transition
  simpa only [MixedSign.normalizer, inv_div_inv, ← Finset.prod_div_distrib] using he

/-- Apply the diagonal comparison to the whole family and its positive part,
then read the resulting scalar from the singleton packet coefficient. -/
theorem mixedSign : MixedSignStatement.{u,t,v,w,i,g,r,o,a,l} := by
  intro hTransition hCross hPair p hp F E lift hbase ψ μ m d X k ε hparity htemp
    W hW htop K B D x y T s hx hy hind hecr P L rm hneg whole plus j b hj hb
  have nz (z : ℂ) (hz : z ^ 2 = 1) : z ≠ 0 := by
    intro hzero
    simp [hzero] at hz
  have hβ : T.beta 0 ≠ 0 :=
    mul_ne_zero (nz _ (T.pos 0).beta_sq) (nz _ (T.neg 0).beta_sq)
  have hpos := nz _ (T.pos s).beta_sq
  have hc := hCross lift hbase ψ μ X k hparity htemp hβ hpos
    (whole.transition hTransition hβ) (plus.transition hTransition hpos)
  have hs := ((hPair D x y T hx hy hind hecr).2 j b hj hb).2 s
  rw [hs, show T.beta s = (T.pos s).beta * rm by rw [MixedPairing.Comparison.beta, hneg]]
  exact hc.1

end Langlands.Endoscopy.CoTempered
