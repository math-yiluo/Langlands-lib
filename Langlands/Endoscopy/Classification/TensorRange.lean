import Langlands.Endoscopy.Classification.TensorCatalog
import Langlands.Endoscopy.Classification.PairedRemainder

/-! # Realizing sums of good blocks and arbitrary conjugate-dual pairs -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind CoTempered Matrix
universe u v w i g r o l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The determinant on a multiset of blocks, evaluated in the actual matrices. -/
def blockDet (G : Index (Quadratic W)) (e : G.extension = K) (L : Multiset B.C.Block)
    (z : ASource nonarchimedean G.Weil) : ℂ :=
  (L.map fun b => ((B.block G e b).val z).val.det).prod

/-- On an ordinary tower the catalogue determinant pulls back to the
product of the actual block determinants, including multiplicities. -/
def OrdinaryDeterminants : Prop :=
  K = none → ∃ q : W →* B.C.U, Function.Surjective q ∧
    ∀ (G : Index (Quadratic W)) (e : G.extension = K) L (w : G.Weil) d a,
      (B.C.det L (q (ground G w)) : ℂ) = B.blockDet G e L ((w,d),a)

end PacketTable

/-- Sufficient conditions for realization at all smaller ranks, including
removal of a repeated block of the prescribed type. -/
def TensorRangeStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {V : Type l} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_M : B.TensorCatalog ρ)
    (_A : PacketCoordinates B), PacketTable.SemisimpleParameters K → B.OrdinaryDeterminants →
    (∀ x, B.Presents x) → StandardRange B ∧ ∀ x, B.PairRemoval x

end Langlands.Endoscopy.Classification
