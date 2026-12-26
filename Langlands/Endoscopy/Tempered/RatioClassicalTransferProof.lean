import Langlands.Endoscopy.Tempered.RatioClassicalTransferStatement
import Langlands.Endoscopy.Tempered.FullClassicalTransferProof
import Langlands.Endoscopy.Tempered.FullOrbitMatching
import Langlands.Endoscopy.Tempered.PositivePairing

/-! # The component index formula from a finite paired occurrence

`ratioClassicalTransfer` proves `RatioClassicalTransferStatement`. The full orbital forms
are first rewritten with auxiliary degrees `q₀` and `p₀` through `fullOrbitMatching`. The
extensions are rescaled by `positivePairing` so that the multiplier of the source
distributions is `idx / ∏ tᵢ`. Then `fullClassicalTransfer` supplies the connected transport.
On a finite paired occurrence above a generic inducing class, the rigidity part of
`positivePairing` shows that the rescaling is trivial. This gives the two index equations
and the compatibility of the transport with the original full operators. -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic Packet

universe u v w i g r o a j t m y l e d h b x s k
universe d₀ d₁ a₁ l₁ e₁ k₁ v₁ p m₀ v₀ k₀ y₀ z₀
universe j₂ k₂ r₂ v₂ w₂ c₂

/-- A complex identity `(q / p) * t = s` between natural numbers with `0 < p` gives the
natural-number identity `q * t = p * s`. -/
private theorem ratioDegree {p q t s : ℕ} (hp : 0 < p)
    (h : ((↑((q : ℝ) / p)) : ℂ) * t = (s : ℂ)) : q * t = p * s := by
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast,
    div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast hp.ne'), mul_comm (s : ℂ)] at h
  exact_mod_cast h

/-- If `q * p₀ = p * q₀` and `q₀ * t = p₀ * s` with `0 < p₀`, then `q * t = p * s`. -/
private theorem ratioAt {p q p₀ q₀ s t : ℕ} (hp : 0 < p₀)
    (hr : q * p₀ = p * q₀) (h : q₀ * t = p₀ * s) : q * t = p * s := by
  apply mul_right_cancel₀ hp.ne'
  calc
    q * t * p₀ = q * p₀ * t := mul_right_comm _ _ _
    _ = p * s * p₀ := by rw [hr, mul_assoc, h, ← mul_assoc, mul_right_comm]

set_option maxHeartbeats 9000000 in
/-- The component index formula and the connected generic action from a common ratio of
the rational orbital covers and a finite paired occurrence above a generic class. -/
theorem ratioClassicalTransfer :
    RatioClassicalTransferStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k,
      d₀,d₁,a₁,l₁,e₁,k₁,v₁,p,m₀,v₀,k₀,y₀,z₀,j₂,k₂,r₂,v₂,w₂,c₂} := by
  intro W _ _ K B D G₀ M allowed ih hecr htensor F _ E _ _ _ _ _ σ hσ G _ _ _ _ _ _ _ _ dg _
    P w _ _ _ _ ν _ ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ
    I _ L Wₘ J π hπ V _ _ ρ e hρ hclasses U₀ χ₀ N ψ axis haxis hψ hsub
    x hx hxpos hxt hpair hsa hmf hinj s ε hcomp hex _ _ _ ν₀ _ hν₀ Uᵣ χᵣ hdet hadm Sᵣ Vᵣ _ _ ρᵣ
    tag label hr htag hequiv hlabel hcoset J' _ pick hpick hstrong hline β axisᵣ hβ hθᵣ
    haxisᵣ hχᵣ hsubᵣ hβeq Match hmres
    Z _ _ _ _ _ _ _ _ _ κ _ Γ O E₁ L₁ _ q R₀ _ _ τ ha hdata
    Eᵣ Lp Lm S₀ δ Fᵣ Gᵣ hmatchᵣ hsrc htgt hspec idx tp tm
    MF _ _ _ _ _ _ _ _ νF _ NF hNF _ _ _ βF hβF χF hloc hχF θ₀ hθ₀ hord hpres hw
    VF _ _ ρF hρF hirr hne perm hperm RF AF SF eF heF Q YF _ _ _ _ _ _ _ η _ UF hU ζ FF TF tF
    ht htr hT hQ hF inc hinc Ξ S T K' _ γ wt p q' p₀ q₀ hp₀ hq₀ hp hq hrq CS CT hfull horder
    Defines U χ C R Δ hP hC hopen hker hU' hχ hcompact hlimit hher hsm hjac Y Δ' hY
  -- Auxiliary target degrees: `p₀` at the residual position and `1` elsewhere.
  let aux := fun i => if i = r then p₀ else 1
  have haux (i) : 0 < aux i := by unfold aux; split <;> omega
  have hprod : (∏ i, aux i) = p₀ := by simp [aux]
  obtain ⟨A₀,D₀,Λ,hA₀,hD₀,hsupp,hsrcF,htgtF,-,-⟩ :=
    fullOrbitMatching O E₁ NF hNF α βF UF hU ζ inc hinc q₀ aux hq₀ haux
      S T γ wt p q' hp hq (fun ξ => by rw [hprod]; exact hrq ξ) CS CT
  have hT₀ : ∀ f g, (∀ ξ, A₀ ξ f = D₀ ξ g) →
      ∑ c, twistedDistribution νF (ρF c) (hρF c) (AF c).toLinearMap f = TF g := by
    intro f g h
    exact hfull f g fun ξ => by rw [← hA₀, ← hD₀, h]
  have hidx : 0 < idx := by
    unfold idx
    cases B.C.kind (B.P x).group <;> decide
  -- Rescale the full extensions so that the source multiplier becomes `idx / ∏ tᵢ`.
  let u := (q₀ : ℝ) / p₀
  obtain ⟨B',F',v,-,hF',hv,hv',hres,hrigid⟩ :=
    positivePairing.{m₀,v₀,o,max b y₀,z₀,c₂,x} νF ρF hρF θ₀ AF A₀ D₀ TF hT₀
      idx (∏ i, tF i) u hidx (Finset.prod_pos fun i _ => ht i) (by unfold u; positivity)
  obtain ⟨A,hA,huniq,hd,hrest⟩ :=
    fullClassicalTransfer.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k,
        d₀,d₁,a₁,l₁,e₁,k₁,v₁,p,m₀,v₀,k₀,y₀,z₀}
      B D G₀ M allowed ih hecr htensor σ hσ dg P w ν r n len sign pos hpos
      μ α θ hμ hθ L ρ e hρ hclasses U₀ χ₀ N ψ axis haxis hψ hsub
      x hx hxpos hxt hpair hsa hmf hinj s ε hcomp hex ν₀ hν₀ Uᵣ χᵣ hdet hadm Sᵣ ρᵣ
      tag label hr htag hequiv hlabel hcoset pick hpick hstrong hline β axisᵣ hβ hθᵣ
      haxisᵣ hχᵣ hsubᵣ hβeq Match hmres κ Γ O E₁ q τ ha hdata δ Fᵣ Gᵣ hmatchᵣ
      hsrc htgt hspec νF NF hNF βF hβF χF hloc hχF θ₀ hθ₀ hord hpres hw ρF hρF
      hirr hne perm hperm B' SF eF heF UF hU ζ FF TF tF ht htr hT hQ hF F' D₀ Λ v
      (fun ξ f g h => by rw [hF', hF' ξ g, hsupp ξ f g h])
      (fun ξ f => hv ξ _ _ (by
        simpa only [u, Complex.ofReal_div, Complex.ofReal_natCast, hprod] using (hsrcF ξ f)))
      htgtF hres hv'
  have hresult := hrest U χ C R Δ hP hC hopen hker hU' hχ hcompact hlimit hher hsm hjac hY
  -- A generic inducing class and a finite paired occurrence above it.
  obtain ⟨a,ha',-⟩ := hresult.2.2.2.2.1
  obtain ⟨c,k,hck,⟨data⟩⟩ := horder a ha'
  have hec := heF c k
  rw [hck] at hec
  obtain ⟨b⟩ := hec
  let j := ((SF c).inc (eF c k)).comp b.symm.toIntertwiningMap
  have hj : Function.Injective j := by
    apply Function.LeftInverse.injective (g := fun y => b ((SF c).proj (eF c k) y))
    intro y
    change b ((SF c).proj _ ((SF c).inc _ (b.symm y))) = y
    rw [(SF c).retract, b.apply_symm_apply]
  let _ : Nontrivial (functionals U₀ χ₀ (π (pick a))) := ha'
  obtain ⟨ω,hω⟩ := exists_ne (0 : functionals U₀ χ₀ (π (pick a)))
  -- Rigidity: the rescaling factor is one.
  obtain ⟨hu,hB,-⟩ := hrigid c data j.toLinearMap (A (pick a)).toLinearMap ω.val hj
    (hA (pick a) c j) (fun h => hω (Subtype.ext h))
    (LinearMap.congr_fun (hresult.2.2.2.2.2.1 (pick a) ω))
  have hdeg := ratioDegree hp₀ hu
  refine ⟨hdeg, fun ξ => ratioAt hp₀ (hrq ξ) hdeg, A, ?_, ?_, hd, hresult⟩
  · intro d b f z
    exact (hA d b f z).trans (LinearMap.congr_fun (hB b) (f z))
  · intro A' hA'
    exact huniq A' fun d b f z => (hA' d b f z).trans (LinearMap.congr_fun (hB b).symm (f z))

end Langlands.Endoscopy.Tempered
