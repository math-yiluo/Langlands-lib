import Langlands.Endoscopy.Tempered.ProjectedRemovalStatement
import Langlands.Endoscopy.Generic.OuterExpansionProof
import Langlands.Endoscopy.Tempered.ClassicalRemovalProof

/-! # Returning the scalar on the supported matches -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic

universe u v w i g r o a j t m y l e d b x s k
universe j' h' a' v' p' o' k' l' s' t'
universe b₁ e₁

open Generic.ClassicalPacket Filter

/-- Averaging by an action on the first factor keeps the compatibility of an
action on the second factor: the two pullbacks commute pointwise. -/
private theorem secondCompatibility {G H : Type h'} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {I : Type j} {Z : Type} [TopologicalSpace Z] {R : Type p'}
    (A : Expansion.{h',j,0,p',l} (G × H) I Z R)
    (c : G ≃ₜ* G) (d : H ≃ₜ* H) (σ ρ : SchwartzBruhat Z →ₗ[ℂ] SchwartzBruhat Z)
    (hρ : OuterCompatible A (productAut (.refl _) d) ρ) :
    OuterCompatible (averagedExpansion A (productAut c (.refl _)) σ)
      (productAut (.refl _) d) ρ := by
  refine ⟨?_,hρ.2⟩
  intro x
  filter_upwards [hρ.1 x] with n hn
  dsimp only [averagedExpansion]
  rw [hn]
  ext ⟨y,z⟩
  rfl

set_option maxHeartbeats 5000000 in
/-- Pass the regular test to projected tests, remove the common scalar there and
return it to the supported comparison. -/
theorem projectedRemoval : ProjectedRemovalStatement.{u,v,w,i,g,r,o,a,j,t,m,y,l,e,d,b,x,s,k,
    j',h',a',v',p',o',k',l',s',t',b₁,e₁} := by
  intro Prow _ _ _ B D G₀ M allowed hecr htensor F _ E _ _ _ _ _ σ hσ
    P w _ _ _ _ ν _ ι _ _ r n len sign pos hpos H _ _ _ _ _ _ _ _ _ μ _ α θ hμ hθ hfin
    I _ L Wₘ J π hπ A V _ _ ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl hsum
    U χ C R Δ hp hd ho hker hu hχ hc hl hgeom hs hm hjac I' _ pick Sₘ dₘ hstrong hfix
    ix Y T Δ' hY F₁ _ _ _ _ _ X₁ X₂ A₂ V₁ V₂ matchTest H' dh σ' weight M'
    B' _ U' χ' htest t₁ t₂ t₃ ht₁ ht₂ ht₃ S _ d hweight hstrong' n₁ u₀ ε op st z s₀ hprop hmatched
  let c₁ := productAut V₁.c (ContinuousMulEquiv.refl X₂.G)
  let c₂ := productAut (ContinuousMulEquiv.refl X₁.G) V₂.c
  let A' := averagedExpansion htest.A Prow.c t₁
  let B₀ := averagedExpansion (averagedExpansion htest.B c₁ t₂) c₂ t₃
  have hsrc := (outerExpansion _ _ _ _ _ htest.source ht₁).1
  have htgt := (outerExpansion _ _ _ _ _ htest.target ht₂).1
  have hboth := (outerExpansion _ _ _ _ _ htgt (secondCompatibility htest.B V₁.c V₂.c t₂ t₃ ht₃)).1
  have htrans : Transfers A' B₀ M' htest.L (fourierTransferFactor htest.ψ htest.β htest.β') htest.Δ := by
    refine ⟨htest.transfer.1, ?_, htest.transfer.2.2⟩
    intro x y hxy
    filter_upwards [htest.transfer.2.1 x y hxy] with n hn
    exact ⟨_,_,hn,rfl,rfl⟩
  let projectedTest : RegularTest Prow.haar dh (occurrenceFamily Δ') σ' M' U χ U' χ' :=
    { htest with A := A', B := B₀, source := hsrc, target := hboth, transfer := htrans }
  obtain ⟨hz, he, hf⟩ := classicalRemoval B D G₀ M allowed hecr htensor σ hσ Prow.haar P w ν r n len sign pos hpos μ α θ
    hμ hθ hfin L A ρ e hρ hdis U₀ χ₀ N ψ axis haxis hψ c Match hres hgl hsum U χ C R Δ
    hp hd ho hker hu hχ hc hl hgeom hs hm hjac pick dₘ hstrong hfix hY dh σ' M' U' χ'
    projectedTest d weight hweight hstrong' _ hprop
  refine ⟨hz, he, hf, ?_⟩
  intro hu hn
  have hidx : (Prow.sourceIndex : ℂ) ≠ 0 := by
    unfold TablePlace.sourceIndex
    cases Prow.B.C.kind (Prow.B.P Prow.x).group <;> norm_num [ECR.Kind.index]
  have hε : ε = 1 := by
    change u₀ * (ε * TablePlace.scale Prow.sourceIndex n₁) = 1 at hz
    simpa only [hu, hn, TablePlace.scale, inv_mul_cancel₀ hidx, one_mul, mul_one] using hz
  refine ⟨hε, ?_⟩
  intro f hs h hmatch
  exact (hmatched f hs h hmatch).trans (by rw [hε, one_mul])

end Langlands.Endoscopy.Tempered
