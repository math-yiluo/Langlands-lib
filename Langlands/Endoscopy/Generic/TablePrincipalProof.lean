import Langlands.Endoscopy.Generic.TablePrincipal
import Langlands.Endoscopy.Generic.OuterExpansionProof
import Langlands.Endoscopy.Generic.PrincipalRealizationProof
import Langlands.Endoscopy.Generic.PrincipalDescentProof
import Langlands.Endoscopy.Generic.TwistedNormProof
import Langlands.Endoscopy.Generic.DescentProof

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory ECR Filter Whittaker Hecke
open Tempered HarmonicAnalysis.UnitConjugation ClassicalPacket
open scoped _root_.Topology Classical

universe u v w i g r o j b h z e a m p k y l q s t f n'

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option maxHeartbeats 1600000 in
/-- Assemble the principal input of classical packet induction and descend ECR1
through the occurrence equivalence at the chosen Whittaker datum. -/
theorem tablePrincipal : TablePrincipalStatement.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,y,l,q,s,t,f,n'} := by
  intro F _ _ _ _ _ W _ _ K B D x X w' occ hpresents htemp hE hlabel p₀ hp E
  let := E.canonicalNormedField
  let := E.canonicalValuativeRel
  let : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
  intro alg σ hσ ψ n hψ hdim G
  let : MeasurableSpace G := _root_.borel G
  have : BorelSpace G := ⟨rfl⟩
  intro θ μ hμ _ α β ρ ha aρ ℓ hmap htwist hirr htρ hℓ hfix C ψ₀ V _ _ _ _ _ _ _
    bV hs hn dV O _ A S t₀ r₀ d T A₀ ht hr hl hg haC hst hinv hd hisol hA
    Y _ J _ M j₀ π M₀ R hExp hM hcoeff hproj hreads Z _ N _ T' Λ std nst c γ Δ
    hc hγ hΔ hstd hnst hf hreg hreg' I D₀ SO U hmatch hT hU H _ _ _ adH adY horb hchart hSO L₀
  obtain ⟨L,hL,_,hD⟩ := principalRealization B D x μ θ α (glTwist_involutive σ (n + 1) hσ)
    hmap htwist ρ.representation ha hirr aρ _ _ ℓ hℓ hfix
  obtain ⟨hlim,hnorm⟩ := twistedNorm p₀ E σ hσ ψ n μ ρ.representation ha hirr L C ψ₀ hs hn dV
    A S t₀ r₀ d ht hr hl (hg L hL) haC hst hinv hd hisol
  have haux : (∀ f, π (π f) = π f) ∧ ∃ M' : Expansion.{h,j,0,p,k} X.G X.Q.I Y J,
      Expands X.μ X.Q.characters M' ∧
      RegularChart.mk M'.chart (fun j => (M'.regular j).comp M'.fourier) = M₀.projected π ∧
      M'.coeff = M.coeff := by
    rcases hproj with h | ⟨a, τ, h, hi, hcompat⟩
    · refine ⟨?_, M, hExp, ?_, rfl⟩ <;> rw [h] <;> intros <;> rfl
    · obtain ⟨he, hp⟩ := outerExpansion X.μ X.Q.characters M a τ hExp hcompat
      refine ⟨?_, averagedExpansion M a τ, he, ?_, rfl⟩
      · rw [h]
        exact hp hi
      · unfold RegularChart.projected
        rw [h]
        rfl
  obtain ⟨hπ,M',he,heq,hco⟩ := haux
  obtain ⟨hE',_,hAdj,hTr⟩ := principalDescent B D x α β π A₀ M₀ T T' A.regular Λ std nst
    d c γ Δ hE hπ hd hc hγ hΔ (fun _ => rfl) hstd hnst hf hreg hreg' θ.toMonoidHom D₀
    SO U hmatch hT hU adH adY horb hchart hSO
  constructor
  · refine ⟨p₀, hp, E, alg, σ, hσ, ψ, hψ, n, hdim, μ, hμ, ρ, ha, hirr, htρ, L, R.projected π,
      V, Y, inferInstance, inferInstance, O, inferInstance, J, inferInstance,
      A₀, M', A.coeff (), d, c * γ, Δ, r₀, j₀, hreads, hD β, hlim, he, hA, ?_, ?_, ?_, hnorm, ?_⟩
    · rw [heq]
      exact hM
    · rw [heq]
      exact hAdj
    · rw [heq]
      exact hTr
    · rw [hco]
      exact hcoeff
  · intro f h hm
    refine (hE' f h hm).trans ?_
    have hsa := TemperedBlocks.sArthur_eq_zero (P := B.P x) (hpresents.2.mp htemp)
    simp only [Spectrum.connectedValue, Spectrum.distribution, hsa, add_zero, map_zero,
      AddChar.map_zero_eq_one, one_mul]
    congr 1
    symm
    apply Fintype.sum_equiv occ
    intro i
    rw [hlabel i]

end Langlands.Endoscopy.Generic
