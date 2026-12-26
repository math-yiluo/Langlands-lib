import Langlands.Endoscopy.Tempered.SelectedSupportStatement
import Langlands.Endoscopy.Tempered.SelectedAction
import Langlands.Endoscopy.Tempered.ConnectedRemovalProof
import Langlands.Endoscopy.Generic.OuterExpansionProof

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open Generic.ClassicalPacket Filter

universe u v w i g r o a j x k s t b l q h j' b' v' e' p' o' k' l' t' h'

private theorem rightCompatibility {G H : Type h'} [Group G] [TopologicalSpace G]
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
theorem selectedSupport : SelectedSupportStatement.{u,v,w,i,g,r,o,a,j,x,k,s,t,b,l,q,h,j',b',v',e',p',o',k',l',t'} := by
  intro P _ _ _ S X adm H htest z hweak
  obtain ⟨Δ, regular, t₁, t₂, t₃, ht₁, ht₂, ht₃⟩ := htest
  have hfix := ((selectedAction P H.cofinal S.Y S.T H.selection).2
    S.N S.η S.U S.χ S.equiv S.align H.equation).2 Δ
  let c₁ := productAut X.first.c (ContinuousMulEquiv.refl X.right.G)
  let c₂ := productAut (ContinuousMulEquiv.refl X.left.G) X.second.c
  let A' := averagedExpansion regular.A P.c t₁
  let B₀ := averagedExpansion (averagedExpansion regular.B c₁ t₂) c₂ t₃
  have hsrc := (outerExpansion _ _ _ _ _ regular.source ht₁).1
  have htgt := (outerExpansion _ _ _ _ _ regular.target ht₂).1
  have hboth := (outerExpansion _ _ _ _ _ htgt
    (rightCompatibility regular.B X.first.c X.second.c t₂ t₃ ht₃)).1
  have htrans : Transfers A' B₀ X.projected regular.L
      (fourierTransferFactor regular.ψ regular.β regular.β') regular.Δ := by
    refine ⟨regular.transfer.1, ?_, regular.transfer.2.2⟩
    intro x y hxy
    filter_upwards [regular.transfer.2.1 x y hxy] with n hn
    exact ⟨_, _, hn, rfl, rfl⟩
  let projectedTest : RegularTest P.haar X.μ (occurrenceFamily Δ) X.σ X.projected S.U S.χ X.U X.χ :=
    { regular with A := A', B := B₀, source := hsrc, target := hboth, transfer := htrans }
  obtain ⟨hz, heq, hval⟩ := connectedRemoval P.haar S.par.P S.par.split.projection S.par.half
    S.U S.χ S.M S.ξ S.ρ S.labels S.lift.levi.toMulEquiv H.closed H.unipotent H.compact H.limit
    H.kernel H.geometry H.smooth H.multiplicity H.strong H.fixed adm S.T Δ hfix X.μ X.σ
    X.projected X.U X.χ projectedTest X.labels (fun _ => 1) X.weight X.strong z hweak.1
  refine ⟨hz, heq, hval, ?_⟩
  intro f hf h hh
  simpa only [hz, one_mul] using hweak.2 f hf h hh

end Langlands.Endoscopy.Tempered
