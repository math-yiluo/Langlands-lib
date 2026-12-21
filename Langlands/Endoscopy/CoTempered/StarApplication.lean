import Langlands.Endoscopy.CoTempered.StarBranches
import Langlands.Endoscopy.CoTempered.StarCatalog
import Langlands.Endoscopy.CoTempered.StarRefined
import Langlands.Endoscopy.CoTempered.ScalarAssembly
import Langlands.Endoscopy.Parameter.CompleteReducibilityStatement

/-! # Scalar induction and the refined diagram on one local system -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates MainDiagram
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u g r i o w t v k a l e h f b j m n s z n₁ f₁ j₁ q d

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {y : N.Occ}
    {T : StarKeyData D B p}

/-- The two induction comparisons after deletion of bad blocks. The domain
of the local models must contain the resulting marked good part. -/
structure StarDeletion (H : StarMarked R S T N y)
    (dom : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S) where
  P : RemovedParameters H
  induced : ∀ {z : Key K} (q : B.Presentation z), GoodPart p q →
    Nonempty (GoodPartInductions.{u,g,r,i,o,t,v,k,a,l,e,h} H P q)
  endpoint : ∀ z : Key K, DeletesBad B x z → z.G = Index.splitEven 1 →
    (B.P z).blocks = {p.gl T.j} + {B.C.dualConj (p.gl T.j)} →
    D.b = 1 → B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 →
    Nonempty (EndpointInduction.{u,g,r,i,o,t,v,k,a,l,e} H P z)
  domain : ∀ Z : GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,h} H P, dom Z.Y

/-- Weil coordinates and parity at good inducing parameters, with a fixed
type of labels for the Jacquet tables. -/
def StarWeilCoordinates (T : StarKeyData D B p) (W : Type w) : Prop :=
  ∃ A : StarGoodBlocks T,
    (∀ j k, (A.block j).base = (A.block k).base →
      B.C.arthurDim ((B.P p.residual).block j) % 2 =
      B.C.arthurDim ((B.P p.residual).block k) % 2) ∧
    Nonempty (W ≃ IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E))
end

variable {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (dom : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S)

/-- Data at the inducing occurrences before the choice of the distinguished
summand. The refined diagram is specified for the very same selection. -/
structure StarPresentationInputs {x : Key G.extension}
    (p : (L.table G.extension).Presentation x) (N : p.Counts) where
  inducing : ((L.table G.extension).packet p.residual).Occ →
    StarInducing.{u,g,max g r,i,o,t,v,k} p
  source : ∀ z, StarSource (inducing z) S z
  existence : ∀ z, ExistenceInputs N S (source z).ρ (inducing z).F.a (inducing z).F.b
  pure : ∀ z (U : StarSelection (L.ops G.extension) N (source z)),
    ((L.table G.extension).P p.residual).bad = 0 → dom U.mark
  deletion : ∀ z (U : StarSelection (L.ops G.extension) N (source z)),
    ((L.table G.extension).P p.residual).bad ≠ 0 →
      Nonempty (StarDeletion.{u,g,max g r,i,o,t,v,k,a,l,e,h} U.mark dom)
  refined : ∀ z (U : StarSelection (L.ops G.extension) N (source z)),
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,f,b,j,m,n} L U.key U.mark.hnt U.paired

set_option maxHeartbeats 2000000 in
/-- Common inputs to the maximal reduction and the one-block calculation.
The ambient rank condition in the Jacquet comparisons is part of `starScope`. -/
structure StarLocalModels (W : Type w) [DecidableEq W]
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (A : PacketCoordinates (L.table G.extension)) where
  charts : A.Charts (L.ops G.extension) G
  factors : Factors charts
  normalized : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    Normalized (L.ops G.extension) p ∧ ResidualScalars (L.ops G.extension) p
  swap : ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x),
    ∃ Z : SwapGeometry (L.ops G.extension) U hx.bound hx.2 p,
      p.t = 1 → SwapGeometry.Reflection.{t,v,k,i,g,max g r,o,a,s,z} Z
  range : StandardRange (L.table G.extension)
  weil : ∀ {x : Key G.extension} {p : (L.table G.extension).Presentation x}
    {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table G.extension) p}
    {N : p.Counts} {y : N.Occ} (H : StarMarked (L.ops G.extension) S T N y),
    starScope L G dom H → ((L.table G.extension).P p.residual).bad = 0 → StarWeilCoordinates T W
  rows : ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l}
      (L.ops G.extension) S W (starScope L G dom),
    ∀ h co, Nonempty (StarRowInputs.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n,q}
      L (G := G) U c h co)
  presentation : ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
    p.t = 1 → ∀ N, (L.ops G.extension).Realizes p N →
    Nonempty (StarPresentationInputs.{u,g,r,i,o,t,v,k,a,l,e,h,f,b,j,m,n} L G dom p N)

/-- Implications for the Jacquet calculation, diagram and maximal reduction. -/
structure StarApplicationLemmas : Prop where
  catalog : StarCatalogStatement.{t,v,k,i,g,max g r,o,d}
  branches : StarBranchesStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n,q}
  steps : StarStepsStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n}
  initial : StarPacketInitialStatement.{u,g,max g r,i,o,w,t,v,k,a,l,s,q}
  shape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k}
  direct : DirectSumLStatement.{u}
  jacquet : StarStepLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,n₁,f₁,j₁,f,b,j,m,n} ∧
    StarJacquetRules.{i,o,w,max o t,max ((max g r)+1) v,(max g r)+1}
  reducible : CompleteReducibilityStatement.{u}
  refined : StarRefinedStatement.{u,g,r,i,o,t,v,k,a,l,f,b,j,m,n}
  duality : ResidualDualityStatement.{u,g,max g r,i,o,t,v,k}
  regular : DiagramRegularityStatement.{g,max g r}
  swap : SwapGeometryStatement.{t,v,k,i,g,max g r,o,a,s,z,u}
  tests : StarTestsStatement.{u,g,r,i,o,w,t,v,k,a,l,max o t,e,h,f,b,j,m,n}
  lemmas : StarLemmas.{u,g,r,i,o,w,t,v,k,a,l,max o t,e,h,f,b,j,m,n}
  assembly : ScalarAssemblyStatement.{u,g,r,i,o,w,t,v,k,a,l,max o t,e,h,f,b,j,m,n,s,z}

set_option maxHeartbeats 2000000 in
/-- The action on the distinguished summands and the scalar assertion use
the same packet table, operators and assigned family. -/
def StarApplicationStatement : Prop :=
  StarApplicationLemmas.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,z,n₁,f₁,j₁,q,d} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G → L.TemperedInput G →
    (∀ H : Index (Quadratic V), H.degree ≤ G.degree → ∀ φ, H.Tempered φ →
      (L.table H.extension).PairingBijection (H.key φ)) →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ (A : PacketCoordinates (L.table G.extension)),
      ∀ {Y : Type d} [Group Y] [TopologicalSpace Y]
        {ρ : ∀ b, ARep nonarchimedean Y ((L.table G.extension).C.dim b)}
        (M : (L.table G.extension).BlockModels ρ), GroundCompatible M →
      ∀ {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
        (dom : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops G.extension) S)
        (W : Type w) [DecidableEq W],
      StarLocalModels.{u,g,r,i,o,w,t,v,k,a,l,e,h,f,b,j,m,n,s,z,n₁,f₁,j₁,q} L G dom W U A →
      (∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
        p.t = 1 → ∀ N, (L.ops G.extension).Realizes p N →
        ∀ C : (L.ops G.extension).Splitting p N, (L.ops G.extension).Distinguished p N C) ∧
      ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
