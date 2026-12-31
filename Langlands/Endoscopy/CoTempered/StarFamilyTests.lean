import Langlands.Endoscopy.CoTempered.StarFamilyReduction
import Langlands.Endoscopy.CoTempered.StarInitialFamily
import Langlands.Endoscopy.CoTempered.MixedPowerModels

/-! # Initial and mixed comparisons on a common bounded Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open ECR.SymmetricBlocks MeasureTheory PadicField.TopologicalData StarFamilyPositions
open Langlands.Correspondence Langlands.Weil.Local MixedPlane
open scoped Classical
universe u g r i o w t v k a l s j z h f₁ q₁ j₃ z₃ s₃ s₄ y b e
universe h₁ m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n s₂ f₀ b₀ d₀ z₀
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 220000

namespace StarFamilyTests

/-- Comparisons with the smaller mixed presentations, on the specified
Jacquet table of this power row. -/
def Mixed {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    (M : (L.table G.extension).TensorCatalog A.M.rep)
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels (L := L) (G := G) (A := A) c} (H : StarPowerRow c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀) :
  letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  TableJacquetData (L.table G.extension) c.X.D.factors.E.field W → Prop :=
  letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  fun J =>
    ∀ D : MixedScalar.Coordinates L c C,
      @MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L G.extension Λ S W _
        (starScope L G (A.domain (L.ops G.extension))) c C D = c.blocks.weilFamily.rep →
      (∀ δ, Z.Z.f δ = C.ρ ↔ δ = D.b) → MixedKeys.TensorTraces c D.names.block → D.names.flip = M.exchange →
      (∃ line : W → M.T, ∀ z, M.shape (D.names.block z) = (line z.1,z.2)) →
      ∀ P : MixedKeys.Pair c D.names (MixedShift.replacement c.X C id rfl rfl),
        MixedPowerRow.Operators.{u,g,r,i,o,t,v,k,a,l,f₀,b₀,d₀,z₀} (L := L) A P.p ∧
        ∃ Ω : MixedTail.Scope H.T.spectrum,
          MixedHead.Comparisons.{u,g,r,i,o,w,t,v,k,a,l,h₁,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,u,s₂}
            (T := H.T) (A := D) P J Ω c.blocks.weilFamily

/-- One set of Jacquet data for the segment, initial, recursive and mixed
calculations in each marked packet case. -/
def Data {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) (u+1) j r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max (g+1) (u+1) j r,l} Λ}
    (A : StarCommonField.{u,g,max (g+1) (u+1) j r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) (u+1) j r,o,s} (L.table G.extension) G.degree)
    (M : (L.table G.extension).TensorCatalog A.M.rep)
    (W : Type w) [DecidableEq W] : Prop :=
  let B := L.table G.extension
  ∀ c : StarPacketCase.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (L := L) (G := G) (A := A) c,
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := T.topology
    let E := c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)
    letI := T.valuativeRel
    letI := T.localField
    letI := T.valuativeExtension
    letI := T.moduleTopology
    ∃ (J : TableJacquetData B c.X.D.factors.E.field W)
      (attached : W → ∀ n, SmoothRep.{0,u,max (g+1) (u+1) j r} ℂ
        (GeneralLinear n c.X.D.factors.E.field) → Prop),
      J.SegAttached T.toLocalFieldData attached ∧ J.AttachedRank attached ∧ J.Tower ∧ Nonempty J.Signs ∧
      (∀ H m H' P, J.levi H m H' = some P → P.FiniteSeries) ∧
      (∀ ρ, J.rank ρ = (c.blocks.basis ρ).1.val) ∧
      ∃ (σ : E.Carrier ≃ₐ[c.X.D.factors.F.Carrier] E.Carrier) (hσ : σ * σ = 1) (hc : Continuous σ)
        (hc' : Continuous σ.symm) (use : W → Prop),
      let act := fun ρ => dualAction (J.rank ρ) σ.toRingEquiv hc hc'
      (∀ ρ, use ρ → StarFamilyGeometry.Rank.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} T J ρ (act ρ)) ∧
      (∀ jac, J.Actual jac → ∀ (x : TableOcc B) (ρ : W) (d : ℕ),
        2 ≤ d → (ρ,d) ∈ x.param Z.M → ∀ C : TableShortening Z.M x ρ d, x.key.G.SameFamily C.key.G →
        StarFamilyGeometry.Transfer.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w,y,b} (L.transfer G.extension) Z.M
          G.degree jac use C) ∧
      (∀ (x : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → (ρ,d) ∈ x.param Z.M →
        use ρ ∧
        (∀ X, attached ρ (J.rank ρ) X → attached ρ (J.rank ρ) (SmoothRep.pullback (act ρ) X)) ∧
        (∀ l, 1 < l → d-2 ≤ l → l ≤ d →
          StarSegmentRows.Positions.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} T J ρ l (act ρ)) ∧
        StarOrdinaryCharts.Comparisons.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w,u} (L.ops G.extension) T J Z.M x ρ d attached ∧
        (J.rank ρ = 1 → d = 3 → InitialPairPackets.Binary.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w,u}
          (L.transfer G.extension) J Z.M ρ)) ∧
      ∀ H : StarPowerRow.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s} (L := L) (G := G) (A := A) c U Z,
      J.Actual H.T.jac →
      (∀ (σ : TableOcc B) ρ d, 2 ≤ d → (ρ,d) ∈ σ.param H.T.L →
        Nonempty (InitialBounded.Segment (H.T.familySpectrum σ) ρ d)) →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P →
          StarInitialFamily.Models.{u,g,r,i,o,w,t,v,k,a,l,s,j,z,h} H P J attached σ hσ hc hc') ∧
        (¬ c.X.Almost P → StarFirstOccurrence.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s} H P J attached ∧
          StarFamilyReduction.Twisted.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,e} (E := E) σ hσ hc J Z.M H.T.jac ∧
          StarGeometricWords.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₃,z₃,s₃,s₄} H P ∧
          ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
            Mixed.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s,h₁,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂,f₀,b₀,d₀,z₀}
              M H C J)

end StarFamilyTests

/-- Use the initial standard modules and the smaller mixed comparisons to
supply the two corresponding clauses of the bounded family reduction. -/
def StarFamilyTestsStatement : Prop :=
  MixedPowerRow.Lemmas.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s,h₁,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂} →
  MixedLeviOrdered.Lemmas.{u,t,v,k,i,g,max (g+1) (u+1) j r,o,a,l,f₀,b₀,d₀,z₀} →
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p} {recip : ReciprocityCandidate F}
    (L : LocalSystem.{t,v,k,i,g,max (g+1) (u+1) j r,o,a} (localWeilGroup F))
    (G : Index (Quadratic (localWeilGroup F))) (C : Comparisons (localWeilGroup F)),
    (L.componentClaims C).Below G → L.ComponentEarly C G →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) (u+1) j r,l} Λ}
      (A : StarCommonField.{u,g,max (g+1) (u+1) j r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) (u+1) j r,o,s} (L.table G.extension) G.degree)
      (_row : StarRowModels.{u,g,max (g+1) (u+1) j r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A)
      (W : Type w) [DecidableEq W],
    StarCuspidalTrace U.J A.P S A.E.segment → A.E.Indexed → (∀ b, BoundedOnWeil (A.E.weil b)) →
    (L.table G.extension).OrdinaryDeterminants → (L.table G.extension).TrivialEndpoint →
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    let A' := StarBounded.field G.degree A
    let U' := StarBounded.family U
    ∀ [∀ H, SecondCountableTopology (B.Y.group H).X],
    StarComponentInputs R G U' → BinaryInput F recip R → BinaryBound B →
    InitialTower.StandardLevi.{t,v,k,i,g,max (g+1) (u+1) j r,o,l} B S → TableAdmissible B →
    (∀ x : TableOcc B, ∃ m, ∃ y : TableIrr B, Standard S (tableDualCode U'.J x) m y) →
    OrderedSwap.Reflections.{t,v,k,i,g,max (g+1) (u+1) j r,o} B → ∀ M : B.TensorCatalog A'.M.rep,
    StarFamilyTests.Data.{u,g,r,i,o,w,t,v,k,a,l,s,j,z,h,f₁,q₁,j₃,z₃,s₃,s₄,y,b,e,h₁,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂,f₀,b₀,d₀,z₀} R G A' U' M W →
    StarFamilyReduction.Data.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s,i,o,o,u,f₁,q₁,j₃,z₃,s₃,s₄,y,b,e} R G A' U' W

end Langlands.Endoscopy.CoTempered
