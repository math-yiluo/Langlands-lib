import Langlands.Endoscopy.CoTempered.MixedImageComparison

/-! # The scalar equation from projected transfer and pair occurrences -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Parameter Parameter.LocalKind MixedPlane PacketCoordinates
open scoped Classical
open Packet Langlands.VirtualRepresentation.Weil Parameter.DualPairs
open scoped PadicField.CanonicalLocalField
universe u r i o w t v k a l s h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ s₂ j z q₁ q₂ f₀ b₀ d₀ z₀
set_option maxHeartbeats 10000000
namespace MixedImagePower

/-- Results for the field, the comparison on the invariant image, the Jacquet
order and the final calculation on both inner presentations. -/
structure Lemmas : Prop where
  field : MixedOrderFieldStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,s,h,y₁,z₁,f}
  orders : MixedOrderField.Lemmas.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,s,h,y₁,z₁,f}
  compare : MixedImageComparisonStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,u,s₂}
  rows : MixedImageComparison.Lemmas.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,u,s₂}
  scope : MixedImageScopeStatement.{u,r,i,o,w,t,v,k,a,l,uc,ul,s,j,z,h,m,q₁,q₂,f₀,b₀,d₀,z₀}
  common : MixedImageScope.Lemmas.{u,r,i,o,w,t,v,k,a,l,uc,ul,s,j,z,q₁,q₂,f₀,b₀,d₀,z₀}
  assemble : MixedComponentComparisonRowsStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,u}
  lift : MixedComponentLiftFamilyStatement.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁}
  steps : MixedLift.Lemmas.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,y₁,z₁,uc,ul}
  caseC : StarCaseCLemmas.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,max u ul,max o t,o,b₁,e₁,j₂,m₁,s₁}
  plane : ComponentStepLemmas.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul}
  parameter : BinaryParameterStatement.{t}
  table : BinaryTableStatement.{t,v,k,i,u,max (u+1) r,o,a}
  split : BinaryPairingStatement.{u,max (u+1) r,i,o}
  tensor : TensorRangeStatement.{t,v,k,i,u,max (u+1) r,o,u}

/-- Realizations on the given Jacquet table and smaller Levi. In good type
the charts apply to expansions with the specified mixed block. -/
def Models (lem : MixedImageScope.Lemmas.{u,r,i,o,w,t,v,k,a,l,uc,ul,s,j,z,q₁,q₂,f₀,b₀,d₀,z₀})
    {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,u,max (u+1) r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{u,max (u+1) r,l} Λ}
    {A : StarCommonField.{u,u,max (u+1) r,i,o,t,v,k,l} (L.table G.extension) S}
    {U : PacketTable.AubertFamily.{t,v,k,i,u,max (u+1) r,o,s} (L.table G.extension) G.degree}
    (M : (L.table G.extension).TensorCatalog A.M.rep)
    (ops : (L.table G.extension).GeometricOperators.{t,v,k,i,u,r,o,u} A.P.F.Carrier)
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope.{u,u,max (u+1) r,i,o,t,v,k,a,l} L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L := L) (G := G) (A := A) c} (H : StarPowerRow.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,s} c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀) : Prop :=
  letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W, J.Actual H.T.jac ∧
    ∀ D : MixedScalar.Coordinates L c C,
      @MixedScalar.Coordinates.ρ.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} V _ _ L G.extension Λ S W _
        (starScope.{u,u,max (u+1) r,i,o,t,v,k,a,l} L G (A.domain (L.ops G.extension))) c C D = c.blocks.weilFamily.rep →
      (∀ δ, Z.Z.f δ = C.ρ ↔ δ = D.b) → MixedKeys.TensorTraces c D.names.block → ∀ flip : D.names.flip = M.exchange,
      (∃ line : W → M.T, ∀ z, M.shape (D.names.block z) = (line z.1,z.2)) →
      ∀ P : MixedKeys.Pair c D.names (MixedShift.replacement c.X C id rfl rfl),
        (L.transfer G.extension).WeilChoices A.M.rep P.x.G ∧
        MixedPowerRow.Operators.{u,u,max (u+1) r,i,o,t,v,k,a,l,f₀,b₀,d₀,z₀} (L := L) A P.p ∧
        (∀ hr : StandardRange (L.table G.extension),
        (letI : CharZero A.P.F.Carrier := Algebra.charZero_of_charZero (Padic A.P.p) A.P.F.Carrier
          ∀ good : (L.table G.extension).C.goodType ((L.table G.extension).P c.key).group (c.pres.gl c.T.j),
          let T := (MixedAllMove.ofCatalog lem.move P hr good M flip).some
          let F : StarFieldModels (c.X.D.factors.place c.T.base) (L.table G.extension) := c.inRange.2.1.1.symm ▸ A.M
          (∀ s, ∃ (Y : (L.transfer G.extension).OrderedCuts P.x (T.move s))
            (Z : (L.transfer G.extension).OrderedCuts P.y s),
            MixedAllGeometry.Charts.{t,v,k,i,u,max (u+1) r,o,a,u,z} A.P.F.Carrier ops.operators.models Y Z) ∧
          ∀ (X : StarData.{u,u,max (u+1) r,i,o}) (E : MixedGamma.Expansion c.X C X),
            SimConj (fun t => (E.A.val t).val) (arthurBlock (c.blocks.weilFamily.rep C.ρ) (C.d - 1).toPNat' 2) →
            Nonempty (MixedImageFamily.DistinctRows.{u,r,i,o,w,t,v,k,a,l,uc,ul,j} lem.keys T E F ops))) ∧
        ((L.table G.extension).C.kind ((L.table G.extension).P P.x).group = .evenO →
          Tempered.InducedLabels.ReflectionChart.{t,v,k,i,u,max (u+1) r,o,a,q₁,q₂} (L.ops G.extension) P.p ∧
          MixedAllReflection.Sign (L.ops G.extension) P.p) ∧
        ∃ Ω : MixedTail.Scope H.T.spectrum,
          MixedImageComparison.Comparisons.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,b₁,e₁,j₂,m₁,s₁,u,s₂}
            (T := H.T) (A := D) P J Ω c.blocks.weilFamily U.J
end MixedImagePower

/-- Case (4c) on the actual power row, with geometric operators and the
assigned Aubert family of the same common field. -/
def MixedImagePowerStatement : Prop :=
  ∀ (lem : MixedImagePower.Lemmas.{u,r,i,o,w,t,v,k,a,l,s,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,s₂,j,z,q₁,q₂,f₀,b₀,d₀,z₀})
    {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {e : ReciprocityCandidate F}
    (L : LocalSystem.{t,v,k,i,u,max (u+1) r,o,a} (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))
    {Λ : Type l} {S : StandardModules.{u,max (u+1) r,l} Λ}
    (A : StarCommonField.{u,u,max (u+1) r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,u,max (u+1) r,o,s} (L.table G.extension) G.degree)
    (M : (L.table G.extension).TensorCatalog A.M.rep)
    (ops : (L.table G.extension).GeometricOperators.{t,v,k,i,u,r,o,u} A.P.F.Carrier)
    (_comp : MixedAllWeights.Comparison A.M U.R) (_star : U.Star)
    (_hj : U.J = (L.table G.extension).duality ops.operators.models)
    (_point : ∀ H, (L.table G.extension).C.kind H ≠ .evenO →
      ((L.table G.extension).index H).degree = 0 → Subsingleton ((L.table G.extension).Y.group H).X)
    (_regular : ∀ q : Key G.extension, q.G.degree ≤ G.degree → q.G.Tempered q.ψ →
      (L.table G.extension).C.kind ((L.table G.extension).P q).group = .evenO →
      ((L.table G.extension).group q).haar.Regular)
    (_reflections : OrderedSwap.Reflections.{t,v,k,i,u,max (u+1) r,o} (L.table G.extension)),
    L.PacketInput G → L.ComponentTemperedInput G → U.Assigned →
    StarCuspidalTrace U.J A.P S A.E.segment → A.E.Indexed → (∀ b, BoundedOnWeil (A.E.weil b)) →
    (∀ b, (L.table G.extension).C.arthurDim b = 1 → ∃ d, A.M.Swapped b d) →
    PacketCoordinates (L.table G.extension) → PacketTable.SemisimpleParameters G.extension →
    (L.table G.extension).OrdinaryDeterminants → BinaryInput F e L → BinaryBound (L.table G.extension) →
    (L.table G.extension).TrivialEndpoint →
    ∀ {W : Type w} [DecidableEq W]
      (c : StarPacketCase.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope.{u,u,max (u+1) r,i,o,t,v,k,a,l} L G (A.domain (L.ops G.extension))))
      (Z : StarRowLabels.{u,u,max (u+1) r,i,o,w,t,v,k,a,l} (L := L) (G := G) (A := A) c) (H : StarPowerRow.{u,u,max (u+1) r,i,o,w,t,v,k,a,l,s} c U Z)
      (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    MixedImagePower.Models.{u,r,i,o,w,t,v,k,a,l,s,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,s₂,j,z,q₁,q₂,f₀,b₀,d₀,z₀} lem.common M ops H C →
    StarPacketMixed (L.ops G.extension) c.X ∧ c.X.D.Equation

#check MixedImagePowerStatement
end Langlands.Endoscopy.CoTempered
