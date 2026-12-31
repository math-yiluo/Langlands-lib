import Langlands.Endoscopy.Classification.LocalAubertPadicMatching
import Langlands.Endoscopy.Classification.BinaryRowsProof
import Langlands.Endoscopy.Classification.ComponentInductionProof
import Langlands.Endoscopy.Classification.GeneralStepProof
import Langlands.Endoscopy.Classification.OrderedImageProof
import Langlands.Endoscopy.Classification.OrderedLiftingProof
import Langlands.Endoscopy.CoTempered.ComponentOrderedFibersProof
import Langlands.Endoscopy.Tempered.CentralExchangeProof
import Langlands.Endoscopy.Tempered.CommonStageProof
import Langlands.Endoscopy.Tempered.DeterminantCovarianceProof
import Langlands.Endoscopy.Tempered.OrderedTemperedMatching
import Langlands.Endoscopy.Tempered.PacketReturnProof
import Langlands.Endoscopy.Tempered.SinglePairProof

/-! Assembly of the row principles for the p-adic co-tempered application. -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalSystem
open Langlands.Weil.Local Tempered Tempered.InducedLabels CoTempered PacketTable.Transfers
open scoped Classical PadicField.CanonicalLocalField
set_option autoImplicit false
universe u v w i r o a l b m d h f j k n z y s t q

variable {row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop}
    (pr : PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d,l})

/-- After the component, generator, binary and ordered calculations the
remaining principles are exactly word support and principal reduction. -/
theorem padicCoPrinciples_iff : PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row ↔
    WordSupport row ∧ PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d,l} := by
  refine ⟨fun rules => ⟨rules.steps.word, rules.principal⟩, ?_⟩
  rintro ⟨word,principal⟩
  exact ⟨binaryRows, ⟨word,singlePair,centralExchange,componentInduction,generalStep,packetReturn⟩,
    ⟨componentOrderedFibers,orderedImage,orderedLifting,orderedTemperedMatching,
      determinantCovariance⟩,principal,orderedAubert⟩

include pr in
theorem PadicCoPrinciples.of_support (word : WordSupport row) :
    PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row :=
  padicCoPrinciples_iff.mpr ⟨word,pr⟩

universe w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20
universe w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40
universe w41 w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 w59 w60
universe w61 w62 w63 w64 w65 w66 w67 w68 w69

include pr in
theorem PadicCoPrinciples.of_common :
    PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q}
      TablePlace.CommonRows.{u,v,w,i,u,max (u+1) r,o,a,
        w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,
        w21,w22,w23,w24,w25,w26,w27,w28,w29,w30,w31,w32,w33,w34,w35,w36,w37,w38,w39,w40,
        w41,w42,w43,w44,w45,w46,w47,w48,w49,w50,w51,w52,w53,w54,w55,w56,w57,w58,w59,w60,
        w61,w62,w63,w64,w65,w66,w67,w68,w69} := by
  apply PadicCoPrinciples.of_support pr
  intro P restricted
  exact commonSupportedWord P

include pr in
theorem PadicCoPrinciples.of_signed :
    PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q}
      TablePlace.SignedRows.{u,v,w,i,u,max (u+1) r,o,a,
        w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,
        w21,w22,w23,w24,w25,w26,w27,w28,w29,w30,w31,w32,w33,w34,w35,w36,w37,w38,w39,w40,
        w41,w42,w43,w44,w45,w46,w47,w48,w49,w50,w51,w52,w53,w54,w55,w56,w57,w58,w59,w60,
        w61,w62,w63,w64,w65,w66,w67,w68,w69} := by
  apply PadicCoPrinciples.of_support pr
  intro P restricted
  exact signedSupportedWord P

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F))) (P : StarPlace.{u,u} (localWeilGroup F))
    (U : ∀ K, (L.table K).AubertFamily.{u,v,w,i,u,max (u+1) r,o,l} G.degree)
    (C : Comparisons (localWeilGroup F))

/-- Joint output with the hypotheses, orbital witnesses and intertwining
consequences accessible at the same index and on the same table. -/
structure PadicOrbitalStage : Prop where
  packet : (L.row.componentClaims C).Hypothesis1104 G
  supplement : L.ComponentSupplement G
  tempered : (L.row.componentClaims C).Hypothesis511 G
  characters : L.ComponentOrbital.{u,v,w,i,u,r,o,a,u,l,b,m,d} G P U
  scalar : (L.row.componentClaims C).CoStage G
  bridge : (L.row.componentClaims C).BridgeInputs G
  relations : (L.row.componentClaims C).CoRelations G
  point : L.PointCoStage G

variable {F L G P U C}

include pr in
theorem PadicOrbitalRows.stage
    (data : L.PadicOrbitalRows.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q} F G P U)
    (word : WordSupport row)
    (rows : ∀ N, N ≤ G.degree → L.row.PadicRows.{u,v,w,i,max (u+1) r,o,a} F C row N)
    (below : (L.row.componentClaims C).Below G) :
    L.PadicOrbitalStage.{u,v,w,i,r,o,a,l,b,m,d} F G P U C := by
  obtain ⟨packet,supp,temp,orb,co,bridge,relations,point⟩ :=
    (PadicCoPrinciples.of_support pr word).orbital rows below data
  exact ⟨packet,supp,temp,orb,co,bridge,relations,point⟩

end Langlands.Endoscopy.Classification.LocalSystem
