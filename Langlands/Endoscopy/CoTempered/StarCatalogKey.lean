import Langlands.Endoscopy.CoTempered.StarBlockAssembly
import Langlands.Endoscopy.Classification.TensorRange
import Langlands.Endoscopy.Classification.IndexParameter

/-! # Realizing the tempered multiset in the given family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u v k i g r o t

/-- Only degree parity and the ordinary determinant are needed beyond
individual tempered blocks of the prescribed type. -/
def StarCatalogKeyStatement : Prop :=
  StarBlockAssemblyStatement.{u} → DirectSumLStatement.{u} → ParityMatrixStatement.{u} →
  IndexParameterStatement.{u} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,k,i,g,r,o} K} {V : Type t} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (_M : B.TensorCatalog ρ)
    (_A : PacketCoordinates B), B.OrdinaryDeterminants → (∀ x, B.Presents x) →
  ∀ (x : Key K) (s : Multiset B.C.Block),
    (∀ b ∈ s, B.C.arthurDim b = 1 ∧ B.C.goodType (B.P x).group b) →
    x.G.degree % 2 = B.C.dimension s % 2 →
    (K = none → B.C.det s = B.C.det (B.P x).blocks) →
  ∃ y : Key K, x.G.SameFamily y.G ∧ y.G.Tempered y.ψ ∧ (B.P y).bad = 0 ∧
    (B.P y).blocks = s

end Langlands.Endoscopy.CoTempered
