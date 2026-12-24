import Langlands.Endoscopy.Tempered.CriticalRealizationStatement

/-! # Construction of the component data from a global lift -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel
open Langlands.Stabilization.StandardModel.ParameterImage

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe U₁ V₁ t l z y M

private theorem finiteCenterOfEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : Finite (Subgroup.center B)) : Finite (Subgroup.center A) := by
  let f : Subgroup.center A → Subgroup.center B := fun x => ⟨e x.val, by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp x.property z]⟩
  exact Finite.of_injective f fun _ _ eq => Subtype.ext (e.injective (congrArg Subtype.val eq))

theorem criticalRealization :
    CriticalRealizationStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,t,l,z,y,M} := by
  intro kernel planes forms image signs finite infinite tests hs ha σ P E deg Z Idx H D C'
    V₀ _ _ N a₀ J e R₀ _ ξ A
  have fc := finiteCenterOfEquiv A.centralizer A.finite
  refine ⟨fc, ?_⟩
  let ψ := CriticalRow.genericImage (datumLGroup (J.datum e.val)) ξ
  have hd : ∃ d : Determinants E.L.signs ψ,
      E.regime = .regular → Finite ψ.scalars ∧ Nonempty (Rotations d) := by
    by_cases hr : E.regime = .regular
    · obtain ⟨fin, d, rot, _⟩ := planes ψ (A.regular hr)
      exact ⟨d, fun _ => ⟨fin, ⟨rot⟩⟩⟩
    · exact ⟨A.exceptional hr, fun h => (hr h).elim⟩
  obtain ⟨d, rot⟩ := hd
  obtain ⟨abelian, identities⟩ := forms image signs hs ha ψ
  obtain ⟨⟨τ, arch, _⟩, choose⟩ := kernel P E.setting E.simple E.places deg A.p A.seed fc E.D A.places
  let T : A.Selection := ⟨d, rot, abelian d,
    (finite tests _ _ _ A.separated).1, τ, arch⟩
  refine ⟨T, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_, identities⟩
    · intro u₀
      change (ξ 1).val.1 = 1
      rw [map_one]
      rfl
    · change (H.Y e.val).D.Splits (J.σ e.val) (A.places.loc (.inl (.inr j)))
      rw [arch]
      obtain ⟨maximal, split⟩ := infinite tests (H.Y e.val).D (J.σ e.val) (τ j)
      exact (split (A.infinity _) (maximal A.compact)).1
  · obtain ⟨j, hj, htest⟩ := choose τ arch
    refine ⟨j, hj, ?_⟩
    intro j' same hv
    obtain ⟨test, cond⟩ := htest j' same hv
    exact ⟨test, fun Q => cond Q d⟩

end Langlands.Endoscopy.Tempered
