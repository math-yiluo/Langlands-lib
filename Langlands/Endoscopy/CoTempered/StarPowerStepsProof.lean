import Langlands.Endoscopy.CoTempered.StarPowerSteps
import Mathlib.Logic.Equiv.Fintype

/-! # The common table in the four branches of the induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l s q f₁ q₁ j₂ z₁ s₂ s₃ h j p z z₂

set_option maxHeartbeats 8000000 in
/-- The induction steps of AGIKMS §§7.2–7.6 on the bounded system, constructed
from the actual Jacquet table of `StarPowerTableStatement` and the row of
`StarPowerRowStatement` on that same table. -/
theorem starPowerSteps :
    StarPowerStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,q,f₁,q₁,j₂,z₁,s₂,s₃,h,j,p,z,z₂} := by
  intro lem row table power initial mvw moves packing bounded V _ _ L G ht pair spec Λ S A U rows W _ names R F models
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
    obtain ⟨Z,matchRow⟩ := row lem.rows L G ht pair spec A U rows names d onto
    let _ := (fieldData d.X.D.factors.F d.X.D.factors.E).topology
    obtain ⟨J,⟨geometry⟩,branch⟩ := models d onto Z
    obtain ⟨T₀,labels,actual,prev⟩ := table power lem.rules.criterion L G G.extension ht pair spec
      (F := d.X.D.factors) (base := d.T.base) d.blocks.basis Z.M J Z.catalog
      (fun x tx => ⟨(Z.coordinates x).some,Z.tempered x tx _⟩) geometry
    obtain ⟨H,rfl⟩ := matchRow T₀ labels prev
    obtain ⟨P,init,first,recurs,mixed⟩ := branch H actual
    let M := lem.models
    let T := H.T
    let D := H.D
    refine ⟨P,?_,?_,?_,?_,mixed⟩
    · intro ha
      obtain ⟨R₀⟩ := init ha
      let N := R₀.N
      let I := R₀.I
      have compare := (initial mvw moves packing M.projection bounded d P T D Z.Z H.perm N I
        R₀.Y R₀.parabolics R₀.moves R₀.bounded H.nobad R₀.line R₀.zero R₀.gaps).2
      obtain ⟨I₀,⟨O⟩,same⟩ := lem.initialBranch d P T D Z.Z H.perm N I (R.presents _)
        H.previous Z.catalog H.action (by
          intro x temp coord
          unfold InitialTemperedLabels
          dsimp only [T]
          rw [H.labels]
          exact Z.tempered x temp coord) (by
          intro good
          obtain ⟨ambient,_⟩ := H.ambient good
          exact ⟨ambient⟩) (fun _ => compare) ha
      exact lem.initial lem.shape lem.direct lem.spectrum d P T D (R.presents _ _) H.previous I₀ O same ha
    · intro hn
      obtain ⟨J⟩ := first hn
      refine ⟨T.system,D.occ,lem.rules.criterion T.spectrum
        (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top,?_,D.values d.lengthParity⟩
      exact ⟨FirstWitnessRealization.ofSpectrum T.spectrum D.occ J.F J.rep D.param J.attached J.twist
        J.aubert J.casselman J.parity J.support (fun ρ n hd hm _ => T.top _ ρ n hd hm) J.detects⟩
    · intro hn C hc
      apply lem.packetA lem.rules.criterion lem.rules.ascend lem.stepA lem.initialZeta lem.raw
        lem.zeta lem.expansion lem.tensor lem.spectrum lem.block lem.segment d C hc T D
      refine JacquetModelA.even.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
        (V := V) (K := G.extension) (B := R.table G.extension)
        (J := R.transfer G.extension) (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
        M.select M.trace M.good M.marks M.word M.insert lem.direct M.ordinary
        M.matchWeil M.sum lem.shape M.projection lem.rules.criterion M.ambient d P T D ?_ hn C hc
      intro h C' ha τ hit param
      rcases recurs.even h C' ha τ hit param with ⟨⟨J⟩,⟨O⟩,off⟩ | boundary
      · exact Or.inl ⟨JacquetInduction.modelA.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂}
          lem.inductionRules lem.cancel lem.lambda M.matchWeil lem.direct M.ordinary O J ha hit off⟩
      · exact Or.inr boundary
    · intro hn C hc
      apply lem.packetB lem.rules.criterion lem.rules.odd lem.stepB lem.sum d C hc T D H.previous
      refine JacquetModelB.odd.{u,g,max g r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,max g r,s₂,s₃}
        (V := V) (K := G.extension) (B := R.table G.extension)
        (J := R.transfer G.extension) (R := R.ops G.extension) (S := S) (W := W) (ok := scope)
        M.select M.trace M.good M.marks M.word M.insert M.matchWeil lem.direct
        M.ordinary lem.shape d P T D H.previous ?_ hn C hc
      intro h C' hb τ hit param
      obtain ⟨⟨J⟩,off⟩ := recurs.odd h C' hb τ hit param
      exact ⟨JacquetInduction.modelB.{u,g,r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃}
        lem.inductionRules d.blocks.weilFamily J hb H.previous hit off⟩
  choose P init first even odd mixed using step
  exact ⟨⟨P,init,first,even,odd,mixed⟩⟩

end Langlands.Endoscopy.CoTempered
