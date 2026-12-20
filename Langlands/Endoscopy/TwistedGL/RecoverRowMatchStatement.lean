import Langlands.Endoscopy.TwistedGL.MainDiagramStatement
import Langlands.Representation.Classification.RegularLanglandsRecovery

/-! # Recovering the twisted match of the rows from the outer Levi -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

universe u v z

set_option maxHeartbeats 1000000 in
/-- The permuted pinned twist of the outer inducing representation is
isomorphic to the original representation as a representation of the Levi. -/
def HasTwistedLeviMatch {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n) (J : Blocks.{u,max u v} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length)) : Prop :=
  letI := F.canonicalTopologicalData.topology
  permutedShape B.reverse σ = B ∧
  ∃ J' : Blocks.{u,max u v} F.canonicalTopologicalData B,
    HEq (permutedBlocks (B := B.reverse) σ (thetaBlocks F c hc hcont B J)) J' ∧
    Nonempty ((B.blockTensor (fun i => (J' i).representation)).Equiv
      (B.blockTensor (fun i => (J i).representation)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
/-- From a single match of the inducing representation recover the numerical
width condition and equivalences of all corresponding tempered blocks, in
any realization of the row quotients. -/
def RecoverRowMatchStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ}, 0 < n → ∀ {B : BlockShape n} (A : Strings B)
    (δ : ∀ i, Blocks.{u,max u v} F.canonicalTopologicalData (A.rows i))
    (σ : Equiv.Perm (Fin B.length)),
    let T := F.canonicalTopologicalData
    let U := UnitaryRowQuotients F B A.rows δ A.rowWeights
    TemperedRows F B A.rows δ →
    (∃ J, U J ∧ HasTwistedLeviMatch.{u,v,z} F c hc hcont B J σ) →
    A.Matches σ ∧ ∀ J, U J →
      ∀ (q : RowMaps F B A.rows δ A.rowWeights J) δ' J' q',
      IsMatchedRows.{u,v,z} F c hc hcont B A.rows δ A.rowWeights J σ q δ' J' q' →
      Nonempty (BlockEquivalences T B J' J) ∧
      Nonempty (∀ i, BlockEquivalences T (A.rows i) (δ' i) (δ i))

end Langlands.Endoscopy.TwistedGL
