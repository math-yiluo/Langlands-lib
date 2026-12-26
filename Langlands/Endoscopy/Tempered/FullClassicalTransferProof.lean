import Langlands.Endoscopy.Tempered.FullClassicalTransferStatement
import Langlands.Endoscopy.Tempered.ClassicalLeviComparisonProof
import Langlands.Endoscopy.Tempered.ClassicalTransferProof
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.LeviGenericMemberProof
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof
import Langlands.Endoscopy.Tempered.CycleNormalizationProof
import Langlands.Endoscopy.Tempered.ResidualFactorTransferProof

/-! # Generic action from the full Levi character identity

`fullClassicalTransfer` proves `FullClassicalTransferStatement`. Single-coordinate matches
come from `residualFactorTransfer` on the residual slot and from `hasCycleBlock_glCycle` with
`cycleNormalization` on each linear block. `classicalLeviComparison` then gives the connected
transports, their compatibility with the full extensions and the unit identity, and
`classicalTransfer` gives the remaining conclusions. -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic Packet

universe u v w i g r o a j t m y l e d h b x s k
universe d₀ d₁ a₁ l₁ e₁ k₁ v₁ p m₀ v₀ k₀ y₀ z₀

/-- Every residual test has a residual match: its extension by zero to the coset of the
component representative is supported, so it has a matching sum of allowed length, which
gives a one-term combination in `ResidualMatch`. -/
private theorem existsResidualMatch {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (allowed : ℕ → Prop)
    (s : A (B.P x).I) (ε : (B.group x).X) (hcomp : ResidualComponent B x s ε)
    (hex : ∀ f : B.S.Test (B.P x).group, B.S.Support (B.P x) s f →
      ∃ (n : ℕ) (y : Fin n → (D.E x s).Tests), (n = 1 ∨ allowed n) ∧
        ECR.Parabolic.MatchesSum (D.E x s) f y)
    (f : SchwartzBruhat (residualGroup B x)) :
    ∃ z, ResidualMatch B x D allowed s ε f z := by
  let φ := cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f
  have hsupp : B.S.Support (B.P x) s φ := by
    intro hkind
    rcases hcomp with ⟨hk, -⟩ | ⟨-, -, -, -, -, a, -, ha, -, hε⟩
    · exact absurd hkind hk
    refine ⟨fun hs y hy => ?_, fun hs y hy => ?_⟩
    · change φ y = 0
      rw [show φ y = _ from cosetTest_val _ _ _ _ _, hε, ite_eq_left hs, inv_one, one_mul]
      exact SchwartzBruhat.extendZero_apply_of_not_mem _ f hy
    · change φ y = 0
      rw [show φ y = _ from cosetTest_val _ _ _ _ _, hε, ite_eq_right hs]
      apply SchwartzBruhat.extendZero_apply_of_not_mem
      intro h
      have he : a⁻¹ * y * y⁻¹ ∈ (B.group x).identity := mul_mem h (inv_mem hy)
      rw [mul_inv_cancel_right] at he
      exact ha (by simpa using inv_mem he)
  obtain ⟨n, y, hn, hy⟩ := hex φ hsupp
  refine ⟨∑ l, (D.E x s).value (y l), 1, fun _ => 1, fun _ => φ, fun _ => n, fun _ => y,
    fun _ => ⟨hn, hsupp, hy⟩, ?_, ?_⟩
  · simp only [Fin.sum_univ_one, one_smul, φ]
  · simp only [Fin.sum_univ_one, one_mul]

set_option maxHeartbeats 7500000 in
/-- The connected transports determined by the full extensions, with the unit identity and
the generic action, in the positive residual case. -/
theorem fullClassicalTransfer :
    FullClassicalTransferStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k,
      d₀,d₁,a₁,l₁,e₁,k₁,v₁,p,m₀,v₀,k₀,y₀,z₀} := by
  intro W _ _ K B D G₀ M allowed ih hecr htensor F _ E _ _ _ _ _ σ hσ G _ _ _ _ _ _ _ _ dg _
    P w _ _ _ _ ν _ ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ
    I _ L Wₘ J π hπ V _ _ ρ e hρ hclasses U₀ χ₀ N ψ axis haxis hψ hsub
    x hx hxpos hxt hpair hsa hmf hinj s ε hcomp hex _ _ _ ν₀ _ hν₀ Uᵣ χᵣ hdet hadm Sᵣ Vᵣ _ _ ρᵣ
    tag label hr htag hequiv hlabel hcoset J' _ pick hpick hstrong hline β axisᵣ hβ hθᵣ
    haxisᵣ hχᵣ hsubᵣ hβeq Match hmres
    Z _ _ _ _ _ _ _ _ _ κ _ Γ O E₁ L₁ _ q R₀ _ _ τ ha hdata
    Eᵣ Lp Lm S₀ δ Fᵣ Gᵣ hmatchᵣ hsrc htgt hspec idx tp tm
    MF _ _ _ _ _ _ _ _ νF _ NF hNF _ _ _ βF hβF χF hloc hχF θ₀ hθ₀ hord hpres hw
    VF _ _ ρF hρF hirr hne perm hperm RF AF SF eF heF Q YF _ _ UF hU ζ FF TF tF ht htr
    hT hQ hF pull src tgt Ξ A₀ D₀ Λ u hsupp hsrcF htgtF hfull hu Defines
  -- The connected Levi action has finite order, since it is induced by `θ₀`.
  have hfin : ∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w.levi)^[z] h = h := by
    have hsemi : Function.Semiconj (fun h => (βF h : MF)) w.levi θ₀ := fun l => (hw l).symm
    obtain ⟨z,hz,hz'⟩ := hord
    refine ⟨z,hz,fun l => βF.injective (Subtype.ext ?_)⟩
    exact (hsemi.iterate_right z l).trans (hz' _)
  -- Every test in one coordinate has a target test with the same orbital sums.
  have hmatch : ∀ i f, ∃ g, ∀ γ, O.factorSum i γ f = E₁.factorSum i γ g := by
    intro i f
    by_cases hi : i = r
    · subst i
      let φ := Hecke.TestFunction.pullback β.symm.toHomeomorph f
      obtain ⟨z,hz⟩ := existsResidualMatch B D x allowed s ε hcomp hex φ
      obtain ⟨g,hg,-⟩ := residualFactorTransfer B D allowed x s ε δ Fᵣ Gᵣ hmatchᵣ φ z hz
      refine ⟨g,fun γ => ?_⟩
      rw [hsrc, htgt]
      exact hg γ
    have hc : Continuous (θ i) := by
      apply ((continuous_apply i).comp (α.continuous.comp (w.levi.continuous.comp
        (α.symm.continuous.comp (continuous_mulSingle (A := H) i))))).congr
      intro z
      change α (w.levi (α.symm (Pi.mulSingle i z))) i = θ i z
      rw [hθ, α.apply_symm_apply, Pi.mulSingle_eq_same]
    have hn : n i ∈ M.blocks := by
      rw [← hpos ⟨i,hi⟩ 0]
      exact List.get_mem _ _
    obtain ⟨a₀,-⟩ := hstrong
    let a := pick a₀
    obtain ⟨hgl,-,hblock⟩ :=
      hasCycleBlock_glCycle D σ hσ θ O E₁ i (n i) (len i) (sign i) (N i) (ψ i) (ρ a i)
        (Match i) _ glCycleSource.{u,v,w,i,g,r,o,a,e,l,d,d₀,y}
        leviGenericMember.{e,d,y,h,m,b,j,x,g,r,i,i} cycleFactorTransfer M ih hn hc
        (hdata i hi a)
    obtain ⟨z,hz⟩ := (cycleNormalization σ hσ (n i) (len i) (sign i) (μ i) (θ i)
      (N i) (ψ i) (ρ a i) (hρ a i).1 (Match i) hgl).1 f
    obtain ⟨g,hg,-⟩ := hblock f z hz
    exact ⟨g,hg⟩
  -- The full identity gives the transports, compatibility and the unit identity.
  obtain ⟨A,hA,_,hunit,_⟩ := classicalLeviComparison B D x s Sᵣ P w ν L tag htag νF NF hNF
    βF hβF χF hloc hχF θ₀ hθ₀ hord hpres hw ρF hρF hirr hne perm hperm AF SF eF heF r μ α θ hθ
    κ Γ O E₁ hmatch q τ ha δ hspec UF hU ζ FF TF tF ht htr hT hQ hF A₀ D₀ Λ u hsupp hsrcF
    htgtF hfull
  have hd : Defines w A := by
    intro f g h
    simpa only [one_mul] using hunit hu f g h
  refine ⟨A,hA,?_,hd,?_⟩
  · -- Uniqueness: test compatibility on an injective intertwiner into a restricted model.
    intro A' hA' d
    obtain ⟨c,k,rfl⟩ := htag d
    obtain ⟨b⟩ := heF c k
    let j := ((SF c).inc (eF c k)).comp b.symm.toIntertwiningMap
    have hj : Function.Injective j := by
      apply Function.LeftInverse.injective (g := fun y => b ((SF c).proj (eF c k) y))
      intro y
      change b ((SF c).proj _ ((SF c).inc _ (b.symm y))) = y
      rw [(SF c).retract, b.apply_symm_apply]
    exact LinearMap.ext fun z => hj ((hA' _ c j z).trans (hA _ c j z).symm)
  · exact classicalTransfer B D G₀ M allowed ih hecr htensor σ hσ dg P w ν r n len sign pos hpos
      μ α θ hμ hθ hfin L A ρ e hρ hclasses U₀ χ₀ N ψ axis haxis hψ hsub
      x hx hxpos hxt hpair hsa hmf hinj s ε hcomp hex ν₀ hν₀ Uᵣ χᵣ hdet hadm Sᵣ ρᵣ
      tag label hr htag hequiv hlabel hcoset pick hpick hstrong hline β axisᵣ hβ hθᵣ
      haxisᵣ hχᵣ hsubᵣ hβeq Match hmres κ Γ O E₁ q τ ha hdata δ Fᵣ Gᵣ hmatchᵣ
      hsrc htgt hspec hd

end Langlands.Endoscopy.Tempered
