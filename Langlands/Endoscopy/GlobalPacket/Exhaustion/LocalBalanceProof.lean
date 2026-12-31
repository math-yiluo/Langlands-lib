import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalBalance

/-! # Extension of the product of the local normalizations -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5800
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.StandardModel

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u v x c g m f h s a w y k r d b e

theorem localBalance : LocalBalanceStatement.{u,v,x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} := by
  intro W _ L P _ ψ F _ _ X _ _ σ p J N E D U ht index R A hP hloc τ tests hd ho he x
  obtain ⟨α, β, hα, hβ, hmain, hrest⟩ := hloc x
  let b := ∏ j ∈ (Finset.univ.disjSum Finset.univ : Finset (D.S ⊕ D.A)), β (.inl j)
  refine ⟨α, b, hα, ?_, ?_⟩
  · apply LinearMap.ext
    intro l
    rw [LinearMap.smul_apply, smul_eq_mul, (hP.1 x l).1, (hP.1 (ψ.s * x) l).2, hmain]
  · have hprod (z : D.Test) : ∏ j ∈ PurePlaces.window z, β j = b := by
      rw [PurePlaces.window, Finset.prod_disjSum,
        Finset.prod_eq_one (s := z.extra) (f := fun j => β (.inr j)) (fun j _ => hβ j), mul_one]
    have eq : Set.EqOn (A.opAway x) ⇑(b • A.endoAway (ψ.s * x)) (Set.range tests) := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.smul_apply, smul_eq_mul]
      change A.opAway x ⟨_, ht.rest_mem z⟩ = b * A.endoAway (ψ.s * x) ⟨_, ht.rest_mem z⟩
      rw [(hP.2 x z).1, (hP.2 (ψ.s * x) z).2, Finset.prod_congr rfl (hrest z),
        Finset.prod_mul_distrib, hprod]
    have hc : Continuous ⇑(b • A.endoAway (ψ.s * x)) :=
      continuous_const.mul (he (ψ.s * x))
    exact LinearMap.ext fun l => (LinearMap.eqOn_span' eq).closure (ho x) hc (hd l)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
