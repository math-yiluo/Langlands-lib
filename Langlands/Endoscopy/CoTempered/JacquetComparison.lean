import Langlands.Endoscopy.CoTempered.JacquetSelection
import Langlands.Endoscopy.CoTempered.JacquetRow
import Langlands.Endoscopy.CoTempered.JacquetChains

/-! # Comparison from the two assigned rows and the negative derivative models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet
open Langlands.MoeglinWaldspurger MixedPoints MixedOccurrence MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h f q j z
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} {δ : Λ} {m n : ℕ}

variable {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- Representation inputs on the distinguished GL line at one rank. Only
the absent odd line needs the central one-block presentation. -/
structure JacquetLineData (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) where
  prime : ℕ
  [isPrime : Fact prime.Prime]
  F : PadicField.{f} prime
  P : F.TopologicalData
  negative : JacquetNegative.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} D F P
  existence : ExistenceInputs c.N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b
  central : ¬Even c.X.D.b → (∀ d, (c.X.block,d) ∉ c.X.φ₀) → Nonempty (JacquetCentral c)
  unique : ∀ (π : (B.group c.key).Irr.{g,r}) (m : HalfMultisegment Λ)
    (τ σ : (B.group c.T.τ).Irr.{g,r}),
    S.IsStandardModule π m τ → S.IsStandardModule π m σ → τ = σ

/-- Obtain the inputs on a single assigned row. This also applies at the
large end of a string exhausting the whole parameter. -/
theorem JacquetLineData.inputs
    (H : JacquetLineData.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} c T D)
    (chains : JacquetChainsStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (criterion : JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (negative : HNTNegativeStatement.{f,q,w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (points : MixedPointsStatement.{f,q}) (runs : HNTRunsStatement.{f,q})
    (hnt : HNTChainsStatement.{f,q,w,max o t,o})
    (central : JacquetCentralStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (A : JacquetAmbient c T D) (laws : A.Laws) : (A.setting laws).Inputs := by
  let _ := H.isPrime
  exact (chains criterion negative points runs hnt central H.negative A laws H.existence).2.2
    H.central H.unique

/-- At the selected smaller packet it suffices to check the permutation
against the original duality when both assignments come from the same family.
The ordered product is required only on the absent odd GL line. -/
theorem JacquetSelection.comparison
    (H : JacquetSelection c C T Z A N Q δ m n)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (labels : SwapLabelsStatement.{t,v,k,i,g,r,o})
    (ambient : JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (chains : JacquetChainsStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (criterion : JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (negative : HNTNegativeStatement.{f,q,w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (points : MixedPointsStatement.{f,q}) (runs : HNTRunsStatement.{f,q})
    (hnt : HNTChainsStatement.{f,q,w,max o t,o})
    (central : JacquetCentralStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (transport : JacquetRunStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (odd : JacquetOddRuleStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j))
    (big : JacquetRow c T D) (small : JacquetRow (H.choice good).b T (H.choice good).E)
    (first : JacquetLineData.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} c T D)
    (last : JacquetLineData.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} (H.choice good).b T (H.choice good).E)
    (run : JacquetRun T C.ρ) (action : JacquetHead.Action D.dual run.U)
    (dual : Z.dual = D.dual)
    (product : ¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
      JacquetProduct.Realized.{u,g,r,i,o,w,t,v,k,a,l,f,q,j,z} c (H.choice good).b C run Q.m₀ δ m n) :
    Nonempty (JacquetChoice.Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} (H.choice good) D) := by
  let P := H.choice good
  obtain ⟨X,_⟩ := big.ambient labels same
  obtain ⟨Y,_⟩ := small.ambient labels (P.same.mp same)
  have laws := ambient X
  have laws' := ambient Y
  have act : JacquetHead.Action P.E.dual run.U := by
    change JacquetHead.Action Z.dual run.U
    rw [dual]
    exact action
  exact ⟨⟨run,X,Y,laws,laws',
    first.inputs chains criterion negative points runs hnt central X laws,
    last.inputs chains criterion negative points runs hnt central Y laws',
    transport criterion odd c P.b C T D P.E run action act,product⟩⟩

end Langlands.Endoscopy.CoTempered
