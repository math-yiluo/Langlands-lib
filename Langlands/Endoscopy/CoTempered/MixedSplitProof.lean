import Langlands.Endoscopy.CoTempered.MixedSplit

/-! # The signed comparison at the marked mixed summand -/

namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t v w i g r o a l z

/-- Identify the two arguments of the crossing independently of the remaining family. -/
private theorem MixedCross.ratio_congr
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {m n m' n' : ℕ} {A : ARep nonarchimedean (weilSubgroup F E) m}
    {G : ARep nonarchimedean (weilSubgroup F E) n}
    {A' : ARep nonarchimedean (weilSubgroup F E) m'}
    {G' : ARep nonarchimedean (weilSubgroup F E) n'}
    (hm : m = m') (hA : HEq A A') (hn : n = n') (hG : HEq G G') :
    MixedCross.ratio lift ψ μ A G = MixedCross.ratio lift ψ μ A' G' := by
  cases hm
  cases hn
  rw [eq_of_heq hA, eq_of_heq hG]

/-- The marked summand has the smaller action and its dual head carries the
inner sign occurring in the rank-corrected gamma quotient. -/
theorem mixedSplit : MixedSplitStatement.{u,t,v,w,i,g,r,o,a,l,z} := by
  intro hSign hTransition hCross hPair hRank hAction hHead hReal hAubert hOrder hActs
    p hp F E lift ψ μ dA dG A₀ G Y V hV htop K B D R x y b P N Q H h L Z hZ M C
    diag T s ops hy hmove j i₀ hres hdual
  obtain ⟨acts, _, _, heads⟩ := hAction hHead hReal hAubert hOrder hActs R P N Q H h L M C
  obtain ⟨k, l₀, hk, hmult, hquot, hsign⟩ := heads j i₀ hres
  refine ⟨acts, l₀, hk.symm.trans hquot, ?_⟩
  have hlabel : (B.packet x).label (N.matchOcc j) = T.dual ((B.packet y).label k) := by
    rw [hk, hdual]
  have hext := hSign hTransition hCross hPair lift Y.base ψ μ Y.X Y.k Y.parity Y.temp
    D y x T s hy C.paired C.characters C.ecr ops.minus ops.whole ops.plus k (N.matchOcc j)
    hmult hlabel
  rw [hRank lift Y.X M diag,
    MixedCross.ratio_congr lift ψ μ Y.mixedDim Y.mixed Y.glDim Y.gl, hmove, hsign s] at hext
  exact hext

end Langlands.Endoscopy.CoTempered
