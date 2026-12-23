import Langlands.Endoscopy.Tempered.CriticalFiniteStatement

/-! # Specializing the finite-place comparison at the selected component -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q j l q L J₀ α β γ δ ε η j' v' j₁ b₁ h₁ z₁ e₁

set_option maxHeartbeats 3000000 in
theorem criticalFinite :
    CriticalFiniteStatement.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      M,J,Z,T,Q,j,l,q,L,J₀,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁} := by
  intro origin glob row packet finite F _ _ A 𝒜 late spectral H restricted site E matched
    P _ _ _ pres
  obtain ⟨degree, ⟨y, sel⟩, cases⟩ :=
    origin glob row packet E pres (restricted site E matched)
  refine ⟨degree, y, sel, ?_⟩
  intro Treal τ Rreal ψ P₁ w₁ J₁ _ ρ I₁ π Y hY R₁ A₁ T selection F₁ _ _ _ _ _
    X₁ X₂ hx hy A₂ V₁ V₂ matchTest β₀ source aux real
  refine finite P pres E.connected E.involutive E.L E.row E.setting E.simple E.places E.infinity
    E.seed E.rules E.arch E.A E.residual E.localSigns E.regime E.pattern E.plus E.reflects
    E.D E.coords E.inputs (fun _ _ _ => cases) Treal τ Rreal ψ P₁ w₁ ρ hY R₁ A₁ selection
    X₁ X₂ hx hy A₂ V₁ V₂ matchTest ?_
  intro C tags z _loc normalizer _stable
  have hz := (sel.2.2 C tags z).1.mp normalizer
  subst z
  exact ⟨source, aux, real⟩

end Langlands.Endoscopy.Tempered
