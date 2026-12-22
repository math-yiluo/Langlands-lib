import Langlands.Endoscopy.Tempered.CriticalStepStatement

/-! # Restriction of the coupled comparisons at fixed degree -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n M J Z T Q U₁ V₁

theorem criticalStep : CriticalStepStatement.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,
    W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁} := by
  intro hp hl hr hc hs ht hd F grp top L 𝒜 late spectral H₀ source C H eq below
    P E matchE assembled finite tests
  have deg := hd P.place E.L E.row E.setting E.simple E.places E.seed assembled tests
  have lower : ∀ Y, Y.Smaller H → CriticalSite.Earlier L spectral Y := by
    intro Y hY
    obtain ⟨_, _, _, _, _, _, _, all, _, unitary, spec⟩ := below Y hY
    exact ⟨all, unitary, spec⟩
  have sub : P.Lower spectral := by
    refine ⟨lower, lower _ deg.smaller, ?_⟩
    obtain ⟨_, pos, neg, both, _⟩ := deg.ordered
    exact ⟨fun h => lower _ (pos.mpr h), fun h => lower _ (neg.mpr h),
      fun h => ⟨lower _ (both h).1, lower _ (both h).2⟩⟩
  have products := source H eq P E matchE assembled finite tests deg sub
  have reads : E.Reads := by
    intro i t h
    dsimp only
    rw [E.D.distinguished.loc.operatorSquare, E.lifts.operatorClass,
      E.D.distinguished.loc.stableSquare, E.lifts.stableClass, E.coords.index, ← h,
      E.coords.localize]
    exact ⟨rfl, rfl⟩
  refine ⟨deg, reads, ?_⟩
  obtain ⟨arthur, mok⟩ := hp hl hr hc hs ht E.A E.regime E.D E.pattern
  cases hseries : E.L.series with
  | arthur =>
    obtain ⟨main, companion⟩ := arthur (products.1 hseries)
    refine ⟨fun h => .inl (main h), fun h => .inl (companion h), ?_⟩
    by_cases h : E.Single
    · exact .inr (.inl (companion h))
    · exact .inl (.inl (main h))
  | mok =>
    have ordinary : E.L.signs.special = false := by
      simp [WeakGlobalization.LocalData.signs, hseries]
    obtain ⟨main, companion⟩ := mok ordinary (products.2 hseries)
    refine ⟨fun h => .inr (main h), fun h => .inr (companion h), ?_⟩
    by_cases h : E.Single
    · exact .inr (.inr (companion h))
    · exact .inl (.inr (main h))

end Langlands.Endoscopy.Tempered
