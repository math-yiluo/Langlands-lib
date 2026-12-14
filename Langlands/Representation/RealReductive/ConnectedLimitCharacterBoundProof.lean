import Langlands.Representation.RealReductive.ConnectedLimitCharacterBoundStatement
import Langlands.Representation.RealReductive.ConnectedLimitRegularCharacter
import Langlands.Representation.RealReductive.ConnectedLimitExponentTransfer
import Langlands.Representation.RealReductive.SignedCartanNumerator

/-! # The uniform character bound for connected limits of discrete series -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace Langlands.RealReductive

universe u v w

set_option maxHeartbeats 1500000 in
theorem connectedLimitCharacterBound :
    ConnectedLimitCharacterBoundStatement.{u,v,w} := by
  intro A _ _ _ _ _ G _ _ _ _ R _ _ μ _ 𝔟 lam Δ δ hlim hirr
  let := R.t2Space
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  refine hlim.exists_bounded_character_of_exponents μ hirr ?_
  intro Θ hΘ
  apply R.hasNonpositiveCartanExponents_of_seedComparison hlim hΘ
  intro lam₁ hr hd hd' hi hi' θ hgrowth hcas hloc
  have hb := hlim.1
  have hΔ := hlim.2.2.1
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hb
  intro t ht τ hp hχ X hX B C _ k d hk hg
  refine R.exists_signed_cartanSliceNumerator (k := k) (d := d) h₀ hb hΔ hr hd hd' hi hi'
    hgrowth hcas ?_ ht hp hχ hX B C hk hg
  intro s hs ν he hinj Y hY B' C' inst g hreg hfix
  exact hloc s hs.1 Y hY B' C' ν he hinj g hreg hfix

end Langlands.RealReductive
