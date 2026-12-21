import Langlands.Endoscopy.Tempered.ClassicalRemovalStatement
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof
import Langlands.Endoscopy.Tempered.ConnectedRemovalProof
import Langlands.Representation.RankinSelberg.WhittakerTypeEquivalence

/-! # Connected scalar removal for the paired operators -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
universe u v w i g r o a j t m y l e d h b x s k
universe j' h' a' v' p' o' k' l' s' t'

set_option maxHeartbeats 2200000 in
/-- Apply the product comparison on all fixed classes, then restrict the generic
summand equations to the selected connected family. -/
theorem classicalRemoval :
    ClassicalRemovalStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k,
      j',h',a',v',p',o',k',l',s',t'} := by
  intro W _ _ K B D G₀ M allowed hecr htensor F _ E _ _ _ _ _ σ hσ G _ _ _ _ _ _ _ _ dg _
    P w _ _ _ _ ν _ ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hfin
    I _ L Wₘ J π hπ A V _ _ ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl hsum
    U χ C R Δ hp hd ho hker hu hχ hc hl hgeom hs hm hjac I' _ pick Sₘ dₘ hstrong hfix
    ix Y T Δ' hY H' _ _ _ _ _ _ _ _ dh _ Z _ σ' matchTest B' _ U' χ' htest S _ d weight
    hweight hstrong' z hprop
  -- A generic member of the selected family gives a fixed class upstairs.
  have : Nonempty J := by
    obtain ⟨b, hb, _⟩ := hstrong
    exact ⟨ix ⟨b, hfix b hb⟩⟩
  -- The weighted product identity is indexed by the entire fixed family.
  have hfull := (classicalGenericAction.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,h,b,x,s,k}
    B D G₀ M allowed hecr htensor σ hσ P w ν r n len sign pos hpos
    μ α θ hμ hθ hfin π hπ A ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl hsum).2.2.2.2.2
  have hgen : FixesGeneric (fun a => w.selfMap (π a) (R a) (A a)) Δ U χ := by
    apply hfull U χ C R Δ hp hd ho hker
    intro a ha
    have hw : IsSmooth ((w.act (π a)).comp P.split.projection) := by
      intro v
      obtain ⟨K, hK⟩ := hs a.val (A a v)
      refine ⟨K, fun k => (A a).injective ?_⟩
      exact ((A a).toIntertwiningMap.isIntertwining _ _ (P.split.projection k.val) v).trans (hK k)
    -- Heredity detects genericity and computes both induced dimensions.
    let E₁ := (bruhatHeredity P.P U P.split.projection P.half χ U₀ χ₀ (π a) hp hu hc hl hχ
      hgeom (hs a.val)).some
    let E₂ := (bruhatHeredity P.P U P.split.projection P.half χ U₀ χ₀ (w.act (π a))
      hp hu hc hl hχ hgeom hw).some
    have h₀ := E₁.toEquiv.nontrivial_congr.mpr ha
    have hdim := hm a.val h₀
    let pull := (Whittaker.functionalsCongr (N := U₀) (θ := χ₀) (A a)).symm
    exact ⟨E₁.finrank_eq.symm.trans hdim,
      (pull.trans E₂).finrank_eq.symm.trans hdim, hw, hjac a h₀⟩
  -- Selection changes the fixed index but keeps the actual summand and inclusion.
  have hsel : FixesGeneric T Δ' U χ := fun a ha => hgen ⟨ix a.1, a.2⟩ ha
  exact connectedRemoval dg P.P P.split.projection P.half U χ U₀ χ₀ (L.select pick)
    dₘ Wₘ hp hu hc hl hχ hgeom (fun b => hs (pick b)) (fun b => hm (pick b)) hstrong hfix
    hY T Δ' hsel dh σ' matchTest U' χ' htest d weight hweight hstrong' z hprop

end Langlands.Endoscopy.Tempered
