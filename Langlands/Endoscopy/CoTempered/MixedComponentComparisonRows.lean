import Langlands.Endoscopy.CoTempered.MixedComponentScalarFamily
import Langlands.Endoscopy.CoTempered.MixedPlaneComponentStep
import Langlands.Endoscopy.CoTempered.MixedPlaneWeight
import Langlands.Endoscopy.Classification.TensorRange

/-! # Mixed scalar step with the component-tempered inner alternatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Parameter Parameter.LocalKind MixedScalar MixedReplacement MixedPlane
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ m
set_option maxHeartbeats 5500000

namespace MixedPlane
variable {W : Type w} [DecidableEq W] {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

section
variable {V : Type t} [Group V] [TopologicalSpace V] {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {K : Option (Quadratic V)} {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}

section
variable (A : Coordinates L c C)
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    {j : Fin P.q.t} (D : InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block))

/-- Rows on the particular inner presentation, with order, products and
comparison data only for realized correspondences. -/
def ComponentOrdinaryRows : Prop :=
  ∀ (N : P.p.Counts) (H : P.q.Counts) (Z : D.p.Counts), (L.ops K).Realizes P.p N →
    ∀ (dual : (L.ops K).Realizes P.q H) (inner : (L.ops K).Realizes D.p Z),
    ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b ∧
    ∃ R : MixedComponentScalar.FamilyRow.{u,g,r,i,o,w,t,v,k,a,l,h} P N H D.p Z,
    ∀ order td te,
      let M := R.models inner dual order td te
      MixedComponentLift.FamilyOrders.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N M R.I A.b
        (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A) ∧
      MixedComponentLift.FamilyRealizations.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
        P N M R.I A.b (@Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L K Λ S W _ ok c C A)

end

/-- Comparison data for the two presentations of the smaller parameter.
The plane row is required only at the forced endpoint lengths and uses
the specified weight on the identity component. -/
structure ComponentComparisonRows (A : Coordinates L c C)
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl)) : Prop where
  norm : PacketCoordinates.Normalized (L.ops K) P.p
  ordinary : ∀ (j : Fin P.q.t)
    (D : InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C id rfl rfl)).map A.names.block)),
    ComponentOrdinaryRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P D
  plane : c.X.D.b = 1 → C.d = 2 → C.t = 2 →
    natBlocks (MixedShift.replacement c.X C id rfl rfl).blocks.base = 0 →
    ∀ (j : Fin P.q.t) (D : InnerKeys P.q j), D.z.G = Index.splitEven 1 →
    ∀ (E : Conditions P D) (weight : D.Weight),
    E.ComponentRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} weight
end

end MixedPlane

/-- Assemble the ordinary inner presentation or the exceptional split plane
at the forced lengths. The hypotheses use component temperedness. -/
def MixedComponentComparisonRowsStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {e : ReciprocityCandidate F}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} (localWeilGroup F)}
    {K : Option (Quadratic (localWeilGroup F))} {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀}
    (_ : MixedKeysStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    (_ : MixedPresentationStatement.{t,v,k,i,g,max g r,o})
    (_ : MixedComponentLiftFamilyStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁})
    (_ : MixedLift.Lemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul})
    (_ : StarCaseCLemmas.{u,g,r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁})
    (_ : ComponentStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul})
    (_ : BinaryParameterStatement.{t}) (_ : BinaryTableStatement.{t,v,k,i,g,max g r,o,a})
    (_ : BinaryPairingStatement.{g,max g r,i,o}) (_ : BinaryInput F e L)
    (_ : BinaryBound (L.table K)) (_ : (L.table K).TrivialEndpoint)
    {Y : Type m} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y ((L.table K).C.dim b)}
    (_ : (L.table K).TensorCatalog ρ) (_ : PacketCoordinates (L.table K))
    (_ : TensorRangeStatement.{t,v,k,i,g,max g r,o,m})
    (_ : PacketTable.SemisimpleParameters K) (_ : (L.table K).OrdinaryDeterminants)
    (_ : C.CaseC) (_ : L.PacketInput c.key.G) (_ : L.ComponentTemperedInput c.key.G)
    (A : Coordinates L c C)
    (_ : ∀ P, ComponentComparisonRows.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} A P),
    StarPacketMixed (L.ops K) c.X ∧ c.X.D.Equation

#check MixedComponentComparisonRowsStatement
end Langlands.Endoscopy.CoTempered
