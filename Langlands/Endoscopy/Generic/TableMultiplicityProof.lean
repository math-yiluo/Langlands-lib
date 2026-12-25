import Langlands.Endoscopy.Generic.TableMultiplicity
import Langlands.Endoscopy.Generic.PrincipalMultiplicityProof
import Langlands.Endoscopy.Generic.PrincipalRealizationProof
import Langlands.Endoscopy.Generic.PrincipalReadsProof
import Langlands.Endoscopy.Generic.TwistedNormProof
import Langlands.Endoscopy.Generic.DescentProof
import Langlands.Representation.Whittaker.MultiplicityOneProof

/-! # Principal multiplicity via the table trace and the normalized extension -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical

universe u v w i g r o j b h z e a m p k y l q

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Summing the connected restriction formula cancels the component index. -/
private theorem tableConnectedSum {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    {I : Type j} [Fintype I] (res : packet.Occ → I) (hP : P.sArthur = 0)
    (f : S.ConnectedTest P.group) (θ : I → ℂ) (hr : RestrictsAt packet res f θ) :
    S.connectedValue P packet f = ∑ i, θ i := by
  have hn : ((C.kind P.group).index : ℂ) ≠ 0 := by
    cases C.kind P.group <;> norm_num [Kind.index]
  simp only [Spectrum.connectedValue, Spectrum.distribution, hP, add_zero, map_zero,
    AddChar.map_zero_eq_one, one_mul]
  rw [← Fintype.sum_fiberwise res (fun i => S.theta P.group (packet.label i) f.val)]
  unfold RestrictsAt at hr
  simp_rw [hr]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn]

set_option maxHeartbeats 1600000 in
theorem tableMultiplicity : TableMultiplicityStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q} := by
  intro F _ _ _ _ _ W _ _ K B D x X w' H occ hpresents htemp hE hlabel p₀ hp E
  let := E.canonicalNormedField
  let := E.canonicalValuativeRel
  let : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
  intro alg σ hσ ψ n G
  let : MeasurableSpace G := _root_.borel G
  have : BorelSpace G := ⟨rfl⟩
  intro θ μ hμ _ α Vρ _ _ ρ ha aρ ℓ hmap htwist hirr hℓ hfix C ψ₀ V _ _ _ _ _ _ _
    bV hs hn dV O _ A S t₀ r₀ d T A₀ ht hr hl hg haC hst hinv hd hisol hA
    J _ M _ b' f U c Δ R M₀ hf ho hU houter hadj htr j₀ hlatt
  let := H.right
  obtain ⟨L, hL, hLℓ, hD⟩ := principalRealization B D x μ θ α (glTwist_involutive σ (n + 1) hσ)
    hmap htwist ρ ha hirr aρ _ _ ℓ hℓ hfix
  obtain ⟨hlim, hnorm⟩ := twistedNorm p₀ E σ hσ ψ n μ ρ ha hirr L C ψ₀ hs hn dV
    A S t₀ r₀ d ht hr hl (hg L hL) haC hst hinv hd hisol
  have hact : UnitWhittakerAction (glFunctionals ψ n ρ) L := by
    refine ⟨⟨ℓ, hℓ⟩, 1, norm_one, ?_⟩
    intro Ω v
    obtain ⟨b, rfl⟩ := (multiplicityOne p₀ hp E n _ ψ ρ ha hirr ℓ Ω hℓ).exists
    change b * ℓ.val (L.op v) = 1 * (b * ℓ.val v)
    rw [hLℓ, one_mul]
  have hsa := TemperedBlocks.sArthur_eq_zero (P := B.P x) (hpresents.2.mp htemp)
  let L₀ := (tablePrincipalTests B D x α H.β).projectedPrincipal H.projection
  have hE' : ECR1Statement (X.full w') L₀ := by
    intro t h hm
    refine (hE t h hm.1).trans ?_
    simp only [Spectrum.connectedValue, Spectrum.distribution, hsa, add_zero, map_zero,
      AddChar.map_zero_eq_one, one_mul]
    congr 1
    symm
    apply Fintype.sum_equiv occ
    intro i
    rw [hlabel i]
  let D₀ := BaseChange.twistedDistribution μ ρ ha L.op.toLinearMap
  have hR : R.Realizes (X.full w') D₀ (∑ i, Character.distribution X.μ (X.Q.π i) (X.Q.adm i)) := by
    refine ⟨hD H.β, fun t h hm => ?_⟩
    rw [LinearMap.sum_apply]
    exact tableConnectedSum (X.full w') (X.labels w').ρ hsa _ (X.θ h)
      ((principalReads B D x X w' H α).2 t h hm)
  have hproj : H.projection = 1 ∨ ∃ (a : X.G ≃ₜ* X.G) (τ : Module.End ℂ (SchwartzBruhat M.Y)),
      H.projection = outerAverage a ∧ OuterCompatible (M.expansion t₀ U) a τ := by
    by_cases he : B.C.kind (B.P x).group = .evenO
    · obtain ⟨τ, hτ⟩ := houter he
      refine Or.inr ⟨H.c, τ, ?_, hτ⟩
      rw [TableChart.projection, ite_eq_left he]
      rfl
    · left
      rw [TableChart.projection, ite_eq_right he]
      rfl
  exact (principalMultiplicity (X.full w') L₀ A₀ D₀ (A.coeff ()) d c Δ M f t₀ U H.projection R
    hf ho ht hU hproj hR hE' hlim hA hadj htr ⟨r₀, hnorm hact⟩ j₀).2 w'.U w'.χ hlatt

end Langlands.Endoscopy.Generic
