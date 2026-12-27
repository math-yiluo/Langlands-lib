import Langlands.Endoscopy.Tempered.CriticalExceptionalStatement

/-! # The exceptional comparison on all labelled terms -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Analysis.OperatorIdeals

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z M d₁ a₁ b₁ c₁ y₁

open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean

set_option maxHeartbeats 3000000 in
theorem criticalExceptional :
    CriticalExceptionalStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,M,d₁,a₁,b₁,c₁,y₁} := by
  intro familyTraces heckeFamily leadingOrbitSums criticalBalance exceptionalExpansion exceptionalLevi
    companionTrace exceptionalFamilies rankOne levels projection weights mult positive blocks lemmas
    hilbert h hs ha P E assembled deg nonreg nonsingle Z Idx H D C' V₀ _ _ N a₀ J e R₀ _ ξ A sel
    j D₀ G ψ φ t₀ c₀ res U₀ cov admiss symm lift bounds hg unitary
  obtain ⟨surj, ⟨π⟩, pres⟩ := familyTraces heckeFamily levels projection weights mult
    leadingOrbitSums positive J t₀ c₀ U₀ cov admiss symm
    (res.traceable t₀ c₀) (res.bounded t₀ c₀ bounds)
  let he := surj e.val lift
  refine ⟨he, π, ?_⟩
  intro sources ρ α hρ hα
  obtain ⟨R, source⟩ := sources ρ α hρ hα
  refine ⟨R, ?_⟩
  intro X C bar adj roots terms sep products
  obtain ⟨M₀, bal, comp, ⟨block⟩, away, P₀, T, B₀, packet, active, fin, loc⟩ :=
    source X C bar adj roots terms sep products
  let Q := FamilyTraces.families J t₀ c₀ U₀ hs ha e.val he X
  let G₀ := FamilyTraces.expansion J t₀ c₀ U₀ hs ha e.val he X cov π
  let b₀ := classicalConstant (outerStabilizer (J.datum e.val) ψ) ψ.Components
  let c := arthurCoefficient D₀ * b₀ / 4
  obtain ⟨_, hp, hb, _, lhs, _⟩ := pres hs ha e.val he X π
  have ids := criticalBalance J φ M₀ hs ha h e X U₀ he bal lhs
  have coeff : (arthurCoefficient D₀ : ℝ) = J.weight e := by
    exact_mod_cast comp.coefficient.symm.trans (J.coefficient e)
  have hD : 0 < arthurCoefficient D₀ := by
    exact_mod_cast (show (0 : ℝ) < arthurCoefficient D₀ from coeff.symm ▸ J.positive e)
  have : Finite (J.datum e.val).Out := by
    rcases finite_or_infinite (J.datum e.val).Out with hfin | hinf
    · exact hfin
    · exact (hD.ne' (by simp [arthurCoefficient, Nat.card_eq_zero_of_infinite])).elim
  have : Finite ψ.Components := X.components.finite
  have hconst : 0 < b₀ := by
    unfold b₀ classicalConstant
    rw [Subgroup.index_eq_card]
    exact mul_pos (by exact_mod_cast Nat.card_pos) (inv_pos.mpr (by exact_mod_cast Nat.card_pos))
  have hc : 0 < c := div_pos (mul_pos hD hconst) (by norm_num)
  obtain ⟨hn, π', hpres, hbound, hfin⟩ := exceptionalExpansion
    exceptionalLevi companionTrace hilbert G₀ e.val P₀ T B₀ c hc hp hb packet active fin
  let H' := ExceptionalExpansion.expansion G₀ e.val P₀ T B₀ c hn π'
  have hi := ((blocks lemmas H'.positive hbound).2 (loc hn π')).1
  obtain ⟨_, _, _, arthur, mok⟩ := exceptionalFamilies rankOne (positive leadingOrbitSums).1
    J φ M₀ hs ha h e D₀ X comp block U₀ he hg ids away H' (fun _ => rfl) hpres hfin hi
  constructor
  · intro _
    refine ⟨fun h => (nonreg h).elim, fun h => (nonreg h).elim,
      fun h hc => (nonsingle ⟨h, hc⟩).elim, ?_⟩
    intro _
    obtain ⟨pair, eq, _⟩ := arthur
    exact ⟨pair, eq⟩
  · intro series
    have generic : ψ.Generic := by
      intro u
      change (ξ 1).val.1 = 1
      rw [map_one]
      rfl
    refine ⟨fun h => (nonreg h).elim, fun h => (nonreg h).elim,
      fun h hc => (nonsingle ⟨h, hc⟩).elim, ?_, ?_⟩
    · intro _ r _ _ tag lab locV _
      obtain ⟨pair, eq, _⟩ := mok (unitary series) (terms.2.2.2.1 generic) (odd2 r) locV
      exact ⟨pair, eq⟩
    · intro _ r _ _ tag _ lab locV _
      obtain ⟨pair, eq, _⟩ := mok (unitary series) (terms.2.2.2.1 generic) (odd3 r) locV
      exact ⟨pair, eq⟩

end Langlands.Endoscopy.Tempered
