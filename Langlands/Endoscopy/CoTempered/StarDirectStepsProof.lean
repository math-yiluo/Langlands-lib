import Langlands.Endoscopy.CoTempered.StarDirectSteps
import Langlands.Endoscopy.CoTempered.StarComponentPowerProof
import Langlands.Endoscopy.CoTempered.StarOddRestrictionProof
import Langlands.Endoscopy.CoTempered.TableSeparationProof
import Langlands.Endoscopy.CoTempered.JacquetAscentProof
import Langlands.Endoscopy.CoTempered.JacquetSelectProof
import Langlands.Endoscopy.CoTempered.JacquetTraceRowsProof
import Langlands.Endoscopy.CoTempered.StarGoodBlocksProof
import Langlands.Endoscopy.CoTempered.JacquetMarksProof
import Langlands.Endoscopy.CoTempered.JacquetWordProof
import Langlands.Endoscopy.CoTempered.JacquetInsertionProof
import Langlands.Endoscopy.CoTempered.JacquetOrdinaryProof
import Langlands.Endoscopy.CoTempered.InitialWeilMatchProof
import Langlands.Endoscopy.CoTempered.InitialFamilySumProof
import Langlands.Endoscopy.CoTempered.JacquetProjectionProof
import Langlands.Endoscopy.CoTempered.JacquetAmbientProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.CoTempered.JacquetChainsProof
import Langlands.Endoscopy.CoTempered.JacquetCriterionProof
import Langlands.Endoscopy.CoTempered.HNTNegativeProof
import Langlands.Endoscopy.CoTempered.MixedPointsProof
import Langlands.Endoscopy.CoTempered.HNTRunsProof
import Langlands.Endoscopy.CoTempered.HNTChainsProof
import Langlands.Endoscopy.CoTempered.JacquetCentralProof
import Langlands.Endoscopy.CoTempered.JacquetRunProof
import Langlands.Endoscopy.CoTempered.JacquetOddRuleProof
import Langlands.Endoscopy.CoTempered.StarShapeProof
import Langlands.Endoscopy.Parameter.DirectSumLProof
import Langlands.Endoscopy.CoTempered.JacquetStepAProof
import Langlands.Endoscopy.CoTempered.JacquetExpansionProof
import Langlands.Endoscopy.CoTempered.InitialTensorProof
import Langlands.Endoscopy.Parameter.WeilSpectrumProof
import Langlands.Endoscopy.CoTempered.JacquetBlockProof
import Langlands.Endoscopy.CoTempered.SegmentZetaProof
import Langlands.Endoscopy.CoTempered.JacquetPacketAProof
import Langlands.Endoscopy.CoTempered.JacquetCaseBProof
import Langlands.Endoscopy.Parameter.SumGammaProof
import Langlands.Endoscopy.CoTempered.StarPacketBProof
import Langlands.Endoscopy.CoTempered.InitialZetaProof
import Langlands.Endoscopy.CoTempered.RawZetaProof
import Langlands.Endoscopy.CoTempered.JacquetZetaProof
import Langlands.Endoscopy.Parameter.SimConjCancelProof
import Langlands.Endoscopy.Parameter.BlockLambdaProof
import Mathlib.Logic.Equiv.Fintype

/-! # From the initial equation and Jacquet data to all packet steps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s f₁ q₁ j₂ z₁ s₂ s₃ z₄

set_option maxHeartbeats 10000000 in
theorem starDirectSteps : StarDirectStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} := by
  intro rowLemmas power V _ _ L G ht pair spec Λ S A U rows W _ names R F models
  have steps := starComponentPower.{u,g,r,i,o,w,t,v,k,a,l,s,0,f₁,q₁,j₂,z₁,s₂,s₃,0,0,0,0,z₄}
  have rules : StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1} :=
    ⟨jacquetCriterion, jacquetAscent, jacquetOddRule⟩
  have M : StarModelLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁} := {
    select := jacquetSelect.{u,g,max g r,i,o,t,v,k,a,l}
    trace := jacquetTraceRows.{u,g,max g r,i,o,w,t,v,k,a,l,s}
    good := starGoodBlocks.{u,g,max g r,i,o,max u 1,t,v,k}
    marks := jacquetMarks.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁}
    word := jacquetWord.{f₁,q₁,max ((max g r)+1) v}
    insert := jacquetInsertion.{g,max g r,l,z₁,j₂}
    ordinary := jacquetOrdinary.{u,g,max g r,i,o,w,t,v,k,a,l}
    matchWeil := initialWeilMatch.{u,w}
    sum := initialFamilySum.{u,w}
    projection := jacquetProjection.{g,r,max (g+1) (r+1) v}
    ambient := jacquetAmbient.{u,g,max g r,i,o,w,t,v,k,a,l,s}
  }
  have inductionRules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁} := {
    labels := swapLabels.{t,v,k,i,g,max g r,o}
    ambient := jacquetAmbient.{u,g,max g r,i,o,w,t,v,k,a,l,s}
    chains := jacquetChains.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁}
    criterion := jacquetCriterion.{w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)}
    negative := hntNegative.{f₁,q₁,w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)}
    points := mixedPoints.{f₁,q₁}
    runs := hntRuns.{f₁,q₁}
    hnt := hntChains.{f₁,q₁,w,max o t,o}
    central := jacquetCentral.{u,g,max g r,i,o,w,t,v,k,a,l}
    transport := jacquetRun.{u,g,max g r,i,o,w,t,v,k,a,l,s}
    odd := jacquetOddRule.{w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)}
    proj := jacquetProjection.{g,r,max (g+1) (r+1) v}
  }
  let scope : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (R.ops G.extension) S :=
    starScope R G (F.domain (R.ops G.extension))
  let Case := StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W scope
  let X := StarPacketCase.X (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
  have complete (c : Case) :
      ∃ R : StarCaseRealization c.X c.T, Function.Surjective R.basis := by
    have equiv : Nonempty (W ≃ (c.X.D.factors.place c.T.base).Label) := by
      rw [c.inRange.2.1.1]
      exact names
    obtain ⟨a⟩ := equiv
    let F := insert c.X.block (Finset.univ.image c.blocks.label)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : F => a j)
      (fun j : F => c.blocks.basis j) (a.injective.comp Subtype.val_injective)
      (c.blocks.basis.injective.comp Subtype.val_injective)
    let b := a.trans σ
    have gl : b c.X.block = c.blocks.basis c.X.block := hσ ⟨_, by simp [F]⟩
    have kept (j) : b (c.blocks.label j) = c.blocks.basis (c.blocks.label j) :=
      hσ ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
    exact ⟨{ c.blocks with
      basis := b.toEmbedding
      gl := c.blocks.gl.trans (congrArg (fun v => ({v} : Multiset _)) gl.symm)
      weil := fun j => (kept j).trans (c.blocks.weil j) },b.surjective⟩
  have step (c : Case) : ∃ P : c.X.Parabolics,
      (c.X.Almost P → c.X.D.Equation) ∧
      (¬ c.X.Almost P → StarCaseData.Derivatives.{u,g,max g r,i,o,w,max o t} c.X P) ∧
      (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA → c.X.Smaller X) ∧
      (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseB → c.X.Smaller X) ∧
      (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC → StarPacketMixed (R.ops G.extension) c.X) := by
    obtain ⟨B,onto⟩ := complete c
    let d : Case := { c with blocks := B }
    obtain ⟨Z,matchRow⟩ := steps.1 rowLemmas L G ht pair spec A U rows names d onto
    let _ := (fieldData d.X.D.factors.F d.X.D.factors.E).topology
    obtain ⟨J,⟨P⟩,branch⟩ := models d onto Z
    have geometry : StarPowerGeometry.{t,v,k,i,g,max g r,o,w,u,z₄} (F := d.X.D.factors)
        J G.degree Z.M d.blocks.basis := by
      refine ⟨P.tower,P.finite,P.nonzero,P.rank,P.signs,P.regular,P.action,P.lower,P.diagrams,?_⟩
      intro jac actual code
      refine starOddRestriction tableSeparation Z.M (F := d.X.D.factors) d.T.base d.blocks.basis
        Z.catalog (R.presents G.extension) ?_
        (fun x => ⟨(Z.coordinates x.key).some,Z.tempered _ x.tempered _⟩) jac code (P.pairs jac actual code)
      have injective {K : Option (Quadratic V)} (x : Key K) (le : x.G.degree ≤ G.degree)
          (tx : x.G.Tempered x.ψ) : Function.Injective ((R.table K).packet x).pairing := by
        obtain ⟨H,rfl,φ⟩ := x
        intro l m e
        exact Subtype.ext ((pair H le φ tx).1 e)
      exact fun x => injective x.key x.occ.property x.tempered
    obtain ⟨T₀,labels,actual,prev⟩ := steps.2.1 power rules.criterion L G G.extension ht pair spec
      (F := d.X.D.factors) (base := d.T.base) d.blocks.basis Z.M J Z.catalog
      (fun x tx => ⟨(Z.coordinates x).some,Z.tempered x tx _⟩) geometry
    obtain ⟨H,rfl⟩ := matchRow T₀ labels prev
    obtain ⟨P,init,first,recurs,mixed⟩ := branch H actual
    let T := H.T
    let D := H.D
    refine ⟨P,init,?_,?_,?_,mixed⟩
    · intro hn
      obtain ⟨J⟩ := first hn
      refine ⟨T.system,D.occ,rules.criterion T.spectrum
        (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top,?_,D.values d.lengthParity⟩
      exact ⟨FirstWitnessRealization.ofSpectrum T.spectrum D.occ J.F J.rep D.param J.attached J.twist
        J.aubert J.casselman J.parity J.support (fun ρ n hd hm _ => T.top _ ρ n hd hm) J.detects⟩
    · intro hn C hc
      apply jacquetPacketA.{u,g,max g r,i,o,w,t,v,k,a,l,s,o} rules.criterion rules.ascend
        jacquetStepA.{u,g,max g r,i,o,w,max o t,o} initialZeta rawZeta
        jacquetZeta.{w} jacquetExpansion.{u,g,max g r,i,o,w} initialTensor.{u,u,w}
        WeilSpectrumProof.weilSpectrumStatement_holds.{u,u} jacquetBlock segmentZeta d C hc T D
      refine JacquetModelA.even.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
        (V := V) (K := G.extension) (B := R.table G.extension)
        (J := R.transfer G.extension) (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
        M.select M.trace M.good M.marks M.word M.insert directSumL.{u} M.ordinary
        M.matchWeil M.sum starShape.{u,g,max g r,i,o,w,t,v,k} M.projection
        rules.criterion M.ambient d P T D ?_ hn C hc
      intro h C' ha τ hit param
      rcases recurs.even h C' ha τ hit param with ⟨⟨J⟩,⟨O⟩,off⟩ | boundary
      · exact Or.inl ⟨JacquetInduction.modelA.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
          inductionRules simConjCancel.{u,0} blockLambda.{u} M.matchWeil
          directSumL.{u} M.ordinary O J ha hit off⟩
      · exact Or.inr boundary
    · intro hn C hc
      apply starPacketB.{u,g,max g r,i,o,w,t,v,k,a,l,s,o} rules.criterion rules.odd
        jacquetCaseB.{u,g,max g r,i,o,w,max o t,o} sumGamma.{u,u} d C hc T D H.previous
      refine JacquetModelB.odd.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂,s₃}
        (V := V) (K := G.extension) (B := R.table G.extension)
        (J := R.transfer G.extension) (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
        M.select M.trace M.good M.marks M.word M.insert M.matchWeil directSumL.{u}
        M.ordinary starShape.{u,g,max g r,i,o,w,t,v,k} d P T D H.previous ?_ hn C hc
      intro h C' hb τ hit param
      obtain ⟨⟨J⟩,off⟩ := recurs.odd h C' hb τ hit param
      exact ⟨JacquetInduction.modelB.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃}
        inductionRules d.blocks.weilFamily J hb H.previous hit off⟩
  choose P init first even odd mixed using step
  exact ⟨⟨P,init,first,even,odd,mixed⟩⟩

end Langlands.Endoscopy.CoTempered
