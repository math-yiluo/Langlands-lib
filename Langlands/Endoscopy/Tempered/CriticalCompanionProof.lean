import Langlands.Endoscopy.Tempered.CriticalCompanionStatement

/-! # Vanishing for the simple and companion traces of a critical row -/

noncomputable section
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M A

set_option maxHeartbeats 4000000 in
theorem criticalCompanion :
    CriticalCompanionStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M,A} := by
  intro kernel traces family levels projection weights mult leading positive place critical
    two packet lin components signs torus supp extend trace hilbert hs ha P E assembled deg p seed center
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
    F T v₀ Uᵥ Wᵥ _ Lᵥ Rᵥ _ ψᵥ pᵥ Xᵥ xᵥ Bᵥ liftsV range levi twisted extra side isolates probe
  obtain ⟨_, presents, bounded, _, lhs, pos⟩ := realize hs ha e.val he X π
  have hv := onto v₀ liftsV
  obtain ⟨_, _, forms, add, πᵥ, presV, boundV⟩ :=
    extend trace hilbert T v₀ Uᵥ hs Xᵥ xᵥ Bᵥ presents bounded hv range levi twisted
  let T' := FamilyCompanion.expansion T v₀ Uᵥ hs Xᵥ xᵥ Bᵥ πᵥ
  obtain ⟨ε, expansions, ready, vanish⟩ :=
    place critical two packet lin components signs torus supp leading hs ha J.system e.val X Q d₀
      side T' generic identities realizes spectrum labels scalars rotations
      (transfer Q d₀ coords) (fun _ => rfl) he presV boundV (isolates πᵥ) probe
  have total : ∀ Y, side.lhs Y = (∑' g, J.traced t₀ c₀ g Y) + extra Y :=
    fun Y => (add Y).2.trans (congrArg (· + extra Y) (lhs Y))
  refine ⟨hv, forms, total, ε, expansions, ready, ?_⟩
  intro b₀ identity
  have zero := vanish b₀ (fun Y => (total Y).trans (identity Y))
  have empty : IsEmpty Bᵥ.I := by
    constructor
    intro l
    have h : (1 / 4 : ℝ) = 0 := zero (.inr l)
    norm_num at h
  refine ⟨?_, empty, ?_⟩
  · intro e'
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    let a : J.Index t₀ c₀ := ⟨e', b, hb⟩
    exact (ne_of_gt (pos (res.finiteMultiplicity t₀ c₀) a)) (zero (.inl a))
  · intro f
    obtain ⟨rep, _, chars⟩ := ((trace hilbert).1 Uᵥ).2 Bᵥ
    have eq := (chars f).2.2.tsum_eq
    rw [tsum_empty] at eq
    refine (forms f).1.trans (Eq.trans ?_ (forms f).2.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))

end Langlands.Endoscopy.Tempered
