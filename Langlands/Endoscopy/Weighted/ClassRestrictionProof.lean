import Langlands.Endoscopy.Weighted.ClassRestriction

/-! # Restricting the moved class integral to the connected centralizer -/

namespace Langlands.Endoscopy.Weighted.Unramified

open SimultaneousTransfer

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- After transport to the moved representative, restriction to the smaller quotient
preserves the original discriminant factor and introduces no volume factor. -/
theorem classRestriction : ClassRestrictionStatement := by
  intro F _ _ _ _ n ι P j Λ D W C q A hP hA G _ _ _ _ _ _ _ _ e he V _ X k hS
    dg _ m hK hmap hsupp htest
  have := P.top.t2
  have := P.top.lc
  have := P.top.sc
  obtain ⟨hint, hmove⟩ := A.move hP hA
  refine hmove.trans (congrArg (fun z : ℂ => (twistedDiscriminantFactor F A.σ : ℂ) * z) ?_)
  exact unitRestriction P.R.space A.U (D.ϕ q) e he X k (D.moved q) inf_le_left hS
    P.R.measure.μ A.moved.dh A.moved.ν A.moved_measures m.closed dg m.dh m.ν m.compat hK hmap
    C.ω A.moved_trivial A.weight (fun h => A.left _ (ClassDescent.UnitData.moved_mem h))
    A.unit A.right hsupp htest A.locallyConstant.continuous.measurable hint

end Langlands.Endoscopy.Weighted.Unramified
