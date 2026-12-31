import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperDescent
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalBalanceProof
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureDescentProof

/-! # Lifting by local balance and descent on the same tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.StandardModel

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u v x c g m f h s a w y k r d b e
universe v' p' r' g' d' w' u₁ u₂ u₃ o

theorem properDescent : ProperDescentStatement.{u,v,x,c,g,m,f,h,s,a,w,y,k,r,d,b,e,
    v',p',r',g',d',w',u₁,u₂,u₃,o} := by
  intro F _ _ X _ _ M D Q q t c A _ _ _ _ _ κ H _ _ J B Y σ S h W wg L P pg ψ p
    A₀ T hs ha hσ O og H₀ e₀ J₀ N E D₀ U ht index R hem hfac hreg
  obtain ⟨hp, hspan, hloc, τ, hd, ho, he, hw, hb⟩ := hfac
  let pure : D₀.Test → X.D.awayTests σ (.inr p) := fun z => ⟨_, ht.rest_mem z⟩
  refine ⟨hem, W, wg, P, pg, L, ψ, p, A₀, hs, ha, hσ, T, O, og, H₀, e₀,
    pureDescent (Z := X) A₀ pure hd ho he T hw hb hs, ?_, hreg⟩
  refine localBalance (X := X) U ht R A₀ hp ?_ hd ho he
  intro x
  obtain ⟨α, β, hα, hβ, hmain, hrest⟩ := hloc x
  refine ⟨α, β, hα, hβ, ?_, hrest⟩
  have eq : Set.EqOn (A₀.opHere x) ⇑(α • A₀.endoHere (ψ.s * x))
      (Set.range (fun l => (⟨_, ht.here_mem l⟩ : X.D.localTests σ (.inr p)))) := by
    rintro _ ⟨l, rfl⟩
    rw [LinearMap.smul_apply, smul_eq_mul, (hp.1 x _).1, (hp.1 (ψ.s * x) _).2]
    exact hmain l
  intro l
  have hl := LinearMap.eqOn_span' eq (show l ∈ _ from by rw [hspan]; exact Submodule.mem_top)
  rw [LinearMap.smul_apply, smul_eq_mul, (hp.1 x l).1, (hp.1 (ψ.s * x) l).2] at hl
  exact hl

end Langlands.Endoscopy.GlobalPacket.Exhaustion
