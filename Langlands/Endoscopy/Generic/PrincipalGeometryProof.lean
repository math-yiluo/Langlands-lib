import Langlands.Endoscopy.Generic.PrincipalGeometry
import Langlands.Endoscopy.Generic.PrincipalAdjointProof
import Langlands.Endoscopy.Generic.PrincipalDescentProof
import Langlands.Endoscopy.Generic.PrincipalLieProof
import Langlands.Endoscopy.Generic.PrincipalRowsProof

/-! # Assembling the projected comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  MeasureTheory Filter ECR Tempered TraceFormula QuotientIntegration BaseChange
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w i g r o a l h k b z p q j m n s t x y d f b₀

set_option maxHeartbeats 1200000 in
theorem principalGeometry : PrincipalGeometryStatement.{u,v,w,i,g,r,o,a,l,h,k,b,z,p,q,j,m,n,s,t,x,y,d,f,b₀} := by
  intro W _ _ K Q D key G _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ L _ _ _ _ _ _ _ _ _ α β π R hE hπ
    μ _ _ _ ν _ ν₀ _ θ ι V δ τ c P u₀ F _ _ _ _ _ ψ X _ _ _ _ _ _ _ _ _ _ bX hs hn dX e
    O _ A₀ J ρ O' _ M _ _ t₀ U I T orb κ SO hθ hi hf hu hd hτ hc he ht hM hT hcomp hmatch
    K' _ _ _ _ _ η Z _ _ _ _ _ _ _ dZ _ eZ hZ R₁ R₂ A B B' C γ Δ rank b b' χ χ' r₀ s₀ t
    hγ hΔ hv hint hv' hint' hA hD ht' hrad hs₁ hs₂ hray hr hr' hrows Ω _ _ E _ _ _ ad lin N hx
    hN hnear hβ hact horb hSO A' B₀
  let := IsModuleTopology.isTopologicalAddGroup F X
  let := IsModuleTopology.isTopologicalAddGroup F M.Y
  obtain ⟨hstd, hnst, hft, _, Λ, ⟨_, hreg, hreg'⟩, _⟩ := principalLie dX.measure
    (isSelfDualBicharacter_pairingCharacter ψ hs hn) dZ hZ M.dY.measure
    (isSelfDualBicharacter_pairingCharacter ψ M.symm M.nondeg) A₀ M.D γ Δ A B B' C χ χ' r₀ s₀ t
    hv hint hv' hint' hA hD ht' hrad hs₁ hs₂ hray
  obtain ⟨U', htw, hgroup⟩ := principalRows μ ν θ ι V δ τ c P u₀ e t₀ A₀.dim T orb κ M.e M.D.dim
    rank U π SO A B B' C hθ hi hf hu hd he ht hT hcomp hr hr' hM.1 hM.2 hrows
  have ha (a : E) := principalAdjoint M (ad a) (lin a) (MulAction.toPerm a) N (hnear a) (hβ a)
    (hact a) hx hN (horb a) SO π (hSO a) t₀ U hM
  refine principalDescent Q D key α β π A' B₀ (pairingFourierSB ψ hs hn dX)
    (bicharacterFourierSB dZ hZ) A₀.regular (fun _ : Unit => Λ) (LieMatches A B) (LieMatches B' C)
    (Real.sqrt τ / Real.sqrt δ) c γ Δ hE hπ (div_pos (Real.sqrt_pos.mpr hτ) (Real.sqrt_pos.mpr hd))
    hc hγ hΔ (fun _ => rfl) hstd hnst hft ?_ ?_ θ.toMonoidHom T SO U' hmatch htw hgroup
    ad (fun a => (lin a).toHomeomorph) (fun a => (ha a).1) (fun a => (ha a).2.1) (fun a => (ha a).2.2)
  · intro x z hxz
    rw [Fintype.sum_unique]
    exact hreg x z hxz
  · intro z y hzy
    conv_rhs => rw [Fintype.sum_unique]
    exact hreg' z y hzy

end Langlands.Endoscopy.Generic
