import Langlands.Endoscopy.CoTempered.InitialRow

/-! # The almost supercuspidal comparison for the common Jacquet datum -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind ECR InitialLanglands Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open GeneralLinear MeasureTheory ECR.SymmetricBlocks InitialAction AubertLevi Finsupp
open scoped Classical
universe u g r i o w t v k a l s j z h
set_option maxHeartbeats 8600000
set_option synthInstance.maxHeartbeats 180000

namespace StarInitialFamily

/-- Comparisons for the original Jacquet operators on the given field,
using the same extension involution as the segment comparisons. -/
def Models {V : Type t} [Group V] [TopologicalSpace V]
    {R : LocalSystem.{t,v,k,i,g,max (g+1) (u+1) j r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max (g+1) (u+1) j r,l} Λ}
    {A : StarCommonField.{u,g,max (g+1) (u+1) j r,i,o,t,v,k,l} (R.table G.extension) S} {W : Type w} [DecidableEq W]
      {c : StarPacketCase.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W
        (starScope R G (A.domain (R.ops G.extension)))}
      {U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) (u+1) j r,o,s} (R.table G.extension) G.degree}
      {Z : StarRowLabels.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (L := R) (G := G) (A := A) c}
      (H : StarPowerRow.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s} c U Z) (P : c.X.Parabolics) :
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    let E := c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)
    letI := T.topology
    TableJacquetData (R.table G.extension) E.Carrier W →
    (W → ∀ n, SmoothRep.{0,u,max (g+1) (u+1) j r} ℂ (GeneralLinear n E.Carrier) → Prop) →
    ∀ σ : E.Carrier ≃ₐ[c.X.D.factors.F.Carrier] E.Carrier,
    σ.trans σ = AlgEquiv.refl → Continuous σ → Continuous σ.symm → Prop :=
  let B := R.table G.extension
  let T := fieldData c.X.D.factors.F c.X.D.factors.E
  let E := c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := T.valuativeExtension
  letI := T.moduleTopology
  let use := fun b => (∃ x : TableOcc B, (b,1) ∈ x.param H.T.L) ∨ b = c.X.block ∧
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀
  let isolated := fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (∀ d, (b,d) ∉ c.X.φ₀)
  fun J att σ hσ hc hc' =>
    let F := c.X.D.factors.F.Carrier
    let T₀ := c.X.D.factors.F.canonicalTopologicalData
    letI := T₀.topology
    letI := T₀.valuativeRel
    letI := T₀.localField
    letI : ∀ n, MeasurableSpace (GeneralLinear n E.Carrier) := fun _ => borel _
    letI : ∀ n, BorelSpace (GeneralLinear n E.Carrier) := fun _ => ⟨rfl⟩
    letI : ∀ n m, MeasurableSpace (Product n m E.Carrier) := fun _ _ => borel _
    letI : ∀ n m, BorelSpace (Product n m E.Carrier) := fun _ _ => ⟨rfl⟩
    ∃ (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) (hm : ∀ n, (μ n).IsHaarMeasure)
      (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max u z,u}) (unit : ∀ b, (ι b).IsUnitary)
      (I : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max (g+1) u j r,o,u} F)
      (Q : InitialTower.System.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} J),
    letI := hm
    let φ := fun b => dualAction (J.rank b) σ.toRingEquiv hc hc'
    let N := fun b d => transport H.perm (H.T.jac b d)
    let D := reflected.{t,v,k,i,g,max (u+1) j r,o,w,u} J φ
    Q.cap = G.degree ∧ U.J = B.duality O.models ∧
    Entries.{t,v,k,i,g,max (u+1) j r,o,w,u} J φ H.D.dual ∧
    (∀ b n X, att b n X → ∃ z, InitialDualTrace c.X.D.factors c.blocks.basis b z ∧
      att z n (SmoothRep.pullback (dualAction n σ.toRingEquiv hc hc') X)) ∧
    (∃ X, HEq X P ∧ J.LeviMatch H.D.occ.code.1 X) ∧
    (∀ b, use b → TableJacquetData.ActualInduction.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} J b 1 (Q.A b)) ∧
    InitialRow.Models.{u,g,r,i,o,w,t,v,k,a,j,z} (R.ops G.extension) (E := E) σ hσ hc μ ι unit I O H.T J Q use isolated att ∧
    (∀ (x y : TableOcc B) b m n, InitialReduced H.T.system x → InitialReduced H.T.system y →
      (b,1) ∈ H.T.system.param x → (H.T.system.param y).count (b,1) ≤ 1 → 0 < m + n →
      (N b 1 ^ (m+1)) (single (H.perm.symm x.code) 1) = 0 →
      ascentJacquet N b m n (single (H.perm.symm x.code) 1) (H.perm.symm y.code) ≠ 0 →
      J.Reaches b (H.perm.symm x.code).1 (m+n) (H.perm.symm y.code).1 →
      ∃ ρ, matrixConstituents (c.mark.ordinary.weil ρ) = {c.blocks.basis b} ∧
        Nonempty (InitialWord.Models.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,l,u,h} S J D
          (H.perm.symm x.code) (H.perm.symm y.code) b ρ m n)) ∧
    InitialMoves.Inputs.{g,max (g+1) (u+1) j r,i,o,w,t,v,k,l,u} S Z.Z.f D

end StarInitialFamily

/-- Produce the direct initial comparison from the tower and the standard
modules of the assigned Aubert duals at all tempered occurrences. -/
def StarInitialFamilyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) (u+1) j r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    ∀ [∀ H, SecondCountableTopology (B.Y.group H).X] (C : Comparisons V),
    (L.componentClaims C).Below G → L.ComponentEarly C G → StarTablePairings R G →
    ∀ {Λ : Type l} (S : StandardModules.{g,max (g+1) (u+1) j r,l} Λ),
    InitialTower.StandardLevi.{t,v,k,i,g,max (g+1) (u+1) j r,o,l} B S → TableAdmissible B →
    ∀ {A : StarCommonField.{u,g,max (g+1) (u+1) j r,i,o,t,v,k,l} B S},
    B.TensorCatalog A.M.rep → PacketCoordinates B → B.OrdinaryDeterminants → B.TrivialEndpoint →
    ∀ {W : Type w} [DecidableEq W]
      {c : StarPacketCase.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W
        (starScope R G (A.domain (R.ops G.extension)))}
      {U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) (u+1) j r,o,s} B G.degree}
      {Z : StarRowLabels.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (L := R) (G := G) (A := A) c}
      (H : StarPowerRow.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s} c U Z) (P : c.X.Parabolics),
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    let E := c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)
    letI := T.topology
    ∀ (J : TableJacquetData B E.Carrier W)
      (att : W → ∀ n, SmoothRep.{0,u,max (g+1) (u+1) j r} ℂ (GeneralLinear n E.Carrier) → Prop)
      (σ : E.Carrier ≃ₐ[c.X.D.factors.F.Carrier] E.Carrier)
      (hσ : σ.trans σ = AlgEquiv.refl) (hc : Continuous σ) (hc' : Continuous σ.symm),
    (∀ b, J.rank b = (c.blocks.basis b).1.val) → J.AttachedRank att →
    J.SegAttached T.toLocalFieldData att → J.Actual H.T.jac →
    (∀ x : TableOcc B, ∃ m, ∃ y : TableIrr B, Standard S (tableDualCode U.J x) m y) →
    (∀ (x : TableOcc B) b d, 2 ≤ d → (b,d) ∈ x.param H.T.L →
      Nonempty (InitialBounded.Segment (H.T.familySpectrum x) b d)) →
    StarInitialFamily.Models.{u,g,r,i,o,w,t,v,k,a,l,s,j,z,h} H P J att σ hσ hc hc' →
    InitialDirect.AtRow.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s,i,o,o,u} H P

end Langlands.Endoscopy.CoTempered
