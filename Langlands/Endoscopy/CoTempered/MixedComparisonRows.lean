import Langlands.Endoscopy.CoTempered.MixedOrdinary
import Langlands.Endoscopy.CoTempered.MixedPlaneRows
import Langlands.Endoscopy.CoTempered.MixedPlaneWeight
import Langlands.Endoscopy.Classification.TensorRange

/-! # The two inner comparisons for a mixed chain -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Parameter Parameter.LocalKind MixedScalar MixedReplacement
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ m
set_option maxHeartbeats 5500000

variable {W : Type w} [DecidableEq W] {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

section
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}

/-- Comparison data for the two presentations of the smaller parameter.
The plane row is required only at the forced endpoint lengths and uses
the specified weight on the identity component. -/
structure ComparisonRows (A : Coordinates L c C)
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)) : Prop where
  norm : PacketCoordinates.Normalized (L.ops K) P.p
  ordinary : ∀ (j : Fin P.q.t)
    (D : InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block)),
    OrdinaryRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P D
  plane : c.X.D.b = 1 → C.d = 2 → C.t = 2 →
    natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0 →
    ∀ (j : Fin P.q.t) (D : InnerKeys P.q j), D.z.G = Index.splitEven 1 →
    ∀ (E : Conditions P D) (weight : D.Weight),
    E.Rows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} weight
end

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {e : ReciprocityCandidate F}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} (localWeilGroup F)}
    {K : Option (Quadratic (localWeilGroup F))} {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}

/-- Produce the mixed packet step and the original scalar equation. Both
branches use the smaller packet hypothesis and component temperedness. -/
theorem ComparisonRows.mixed
    (keys : MixedKeysStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    (present : MixedPresentationStatement.{t,v,k,i,g,max g r,o})
    (lift : MixedLiftFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁})
    (lem : MixedLift.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul})
    (lemC : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁})
    (step : StepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul})
    (parameter : BinaryParameterStatement.{t}) (table : BinaryTableStatement.{t,v,k,i,g,max g r,o,a})
    (split : BinaryPairingStatement.{g,max g r,i,o}) (binary : BinaryInput F e L)
    (bound : BinaryBound (L.table K)) (point : (L.table K).TrivialEndpoint)
    {Y : Type m} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y ((L.table K).C.dim b)}
    (M : (L.table K).TensorCatalog ρ) (coord : PacketCoordinates (L.table K))
    (tensor : TensorRangeStatement.{t,v,k,i,g,max g r,o,m})
    (ss : PacketTable.SemisimpleParameters K) (det : (L.table K).OrdinaryDeterminants)
    (hc : C.CaseC) (packet : L.PacketInput c.key.G) (temp : L.ComponentTemperedInput c.key.G)
    (A : Coordinates L c C)
    (rows : ∀ P, ComparisonRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P) :
    StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation := by
  have range := (tensor M coord ss det (L.presents K)).1
  have cat := (starCatalog coord M.toBlockModels M.compatible).1
  have bt := binaryTempered F e parameter
  obtain ⟨P⟩ := keys c C hc range A.names id rfl rfl (fun _ _ => rfl)
  let j : Fin P.q.t := ⟨0,by rw [P.one']; decide⟩
  rcases innerAlternative P range present hc (fun _ _ => rfl) j with
    ⟨⟨D⟩⟩ | ⟨D,base,plane,dim,hb,hd,ht,empty⟩
  · exact ((rows P).ordinary j D).mixed lift lem lemC hc packet temp range cat bt bound (rows P).norm
  · have E : Conditions P D :=
      ⟨base,dim,range,LineParity.of_tensor M,split,bt,bound,point,temp,(rows P).norm⟩
    have mid : P.q.residual.G.degree ≤ P.y.G.degree := by rw [P.q.balance]; omega
    have small : P.y.G.degree ≤ c.key.G.degree := by rw [P.group]; exact P.smaller.le
    have le := (mixedDegree P).1.trans (mid.trans small)
    obtain ⟨weight⟩ := D.weight binary parameter table temp le base dim (D.goodLine (P := P) range dim E.good)
    exact (E.mixed step hc (fun _ _ => rfl) packet
      ((rows P).plane hb hd ht empty j D plane E weight)).2

end Langlands.Endoscopy.CoTempered.MixedPlane
