import Langlands.Endoscopy.Tempered.CriticalSpectralStatement

/-! # Supplementary vanishing for the Hecke traces of a critical row -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M A

set_option maxHeartbeats 3000000 in
theorem criticalSpectral :
    CriticalSpectralStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,A} := by
  intro kernel traces family levels projection weights mult leading positive place critical
    two packet lin components signs torus supp hs ha P E assembled deg p seed center
    Z Idx H D C' V₀ _ _ N a₀ J e places τ arch φ t₀ c₀ res U₀ cov admiss symm lifts bounds
  obtain ⟨j, hj, selected⟩ :=
    (kernel P E.setting E.simple E.places deg p seed center E.D places).2 τ arch
  obtain ⟨onto, ⟨π⟩, realize⟩ :=
    traces family levels projection weights mult leading positive J t₀ c₀ U₀ cov admiss symm
      (res.traceable t₀ c₀) (res.bounded t₀ c₀ bounds)
  have he := onto e.val lifts
  refine ⟨he, π, j, hj, ?_⟩
  intro j' hseries hj'
  obtain ⟨test, transfer⟩ := selected j' hseries hj'
  refine ⟨test, ?_⟩
  intro W₀ _ L R₀ _ ψ d₀ X Q generic identities realizes spectrum labels scalars rotations coords
    F T isolates probe
  obtain ⟨_, presents, bounded, _, lhs, pos⟩ := realize hs ha e.val he X π
  obtain ⟨ε, expansions, ready, vanish⟩ :=
    place critical two packet lin components signs torus supp leading hs ha J.system e.val X Q d₀
      F.spectral T generic identities realizes spectrum labels scalars rotations
      (transfer Q d₀ coords) (fun _ => rfl) he presents bounded isolates probe
  refine ⟨lhs, ε, expansions, ready, ?_⟩
  intro b₀ identity e'
  have zero := vanish b₀ (fun Y => (lhs Y).trans (identity Y))
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  let a : J.Index t₀ c₀ := ⟨e', b, hb⟩
  exact (ne_of_gt (pos (res.finiteMultiplicity t₀ c₀) a)) (zero a)

end Langlands.Endoscopy.Tempered
