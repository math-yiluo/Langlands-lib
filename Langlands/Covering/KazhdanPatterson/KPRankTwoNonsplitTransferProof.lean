import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitOrbital
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitTransfer

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Nonsplit Filter GeneralLinear.Iwasawa HarmonicAnalysis
open NormalizedTwoCocycle.Extension (inl projection)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem kpRankTwoNonsplitTransfer : KPRankTwoNonsplitTransferStatement := by
  intro F _ _ _ _ _ n _ he hζ hn hA H hH hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro ft p _ hp
  obtain ⟨hd,hs⟩ := hp
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply,hilbertNormResiduePairing_skew hζ (.inr hH) x y,
      inv_inv,inv_mul_cancel]
  have hK (t u : Fin 2 → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin 2 → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply,hK,determinantTwist_apply,zpow_zero,mul_one]
  obtain ⟨f₀,h₀,heq⟩ := projected_test hζ G ε ft
  obtain ⟨f₁,h₁,hL₁⟩ := remove_scalar hn he hζ H hH G hG ε f₀ h₀ hd
  obtain ⟨f₂,h₂,hL₂⟩ := upper_test G D.continuous_projection f₁ h₁
  have ha := (kpRankTwoSlopeSign F n he hζ p hd hs).1
  rw [← center_pow he ha hd] at hL₂
  obtain ⟨g,hg⟩ := stable_test K H hn he hζ hH hG D hd hs f₂ h₂
  obtain ⟨f,hf⟩ := extend_test hd (weight n p • g)
  refine ⟨f,?_⟩
  filter_upwards [nearby_nonsq hd,weight_constant n hd,hf,
    (continuous_powerParam n hd).eventually hL₂, eventually_nhdsWithin_iff.mp hg]
    with q hq hw hfq hLq hgq
  intro x hx hr
  have good := good_of_regular hq hx hr
  have he' := orbit_coord x hx (nonsq_det hq) (upper_ne x hx hq)
  apply kpHeckeIntegralIdentity_of_conj hn K H 0 (rep (coord x))⁻¹ x
  rw [inv_inv,show rep (coord x) * x * (rep (coord x))⁻¹ = companion q by
    calc
      _ = rep (coord x) * ((rep (coord x))⁻¹ * companion q * rep (coord x)) *
          (rep (coord x))⁻¹ := by rw [he']
      _ = _ := by group]
  have hm := match_upper K H hn good g f f₂ (by
    intro y hy
    rw [hfq y hy,hw]
    rfl) (hgq good)
  intro ν hν hInv
  obtain ⟨L,hL,hShift,hParam⟩ := orbital_form good G D _
    (projection_kpTwistedStarMap hn K H 0 (companion q)) (star_commutes K H hn q) ν hInv
  have hEq : L f₂ = L f₀ := (hLq L hShift hParam).trans (hL₁ L hShift)
  rw [← heq,← hL,← hEq,hL]
  exact hm ν hν hInv

end Langlands.KazhdanPatterson
