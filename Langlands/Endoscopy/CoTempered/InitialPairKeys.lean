import Langlands.Endoscopy.CoTempered.StarCatalogKey
import Langlands.Endoscopy.CoTempered.TableSpectrum

/-! # Adjoining and removing two equal good blocks on a bounded table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open scoped Classical
universe t v k i g r o s

namespace InitialPairKeys
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- A single GL block over the residual key, with the split-plane
exception stated separately from the regular presentation. -/
structure Pair (c : B.C.Block) (x y : TableOcc B) : Prop where
  family : y.key.G.SameFamily x.key.G
  degree : y.key.G.degree = x.key.G.degree + 2 * B.C.dim c
  blocks : (B.P y.key).blocks = (B.P x.key).blocks + {c} + {c}
  good : B.C.goodType (B.P y.key).group c
  dual : B.C.dualConj c = c
  ordinary : (x.key.G = Index.splitEven 0 → B.C.dim c ≠ 1) →
    ∃ p : B.Presentation y.key, p.residual = x.key ∧ p.t = 1 ∧ ∀ j, p.gl j = c
  plane : x.key.G = Index.splitEven 0 → B.C.dim c = 1 → y.key.G = Index.splitEven 1

end InitialPairKeys
open InitialPairKeys

/-- Realize both directions of the pair operation before imposing any
induction model or any comparison of packet characters. -/
def InitialPairKeysStatement : Prop :=
  StarCatalogKeyStatement.{t,v,k,i,g,r,o,s} → StarBlockAssemblyStatement.{t} →
  DirectSumLStatement.{t} → ParityMatrixStatement.{t} → IndexParameterStatement.{t} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Y : Type s} [Group Y] [TopologicalSpace Y]
    {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)} (_M : B.TensorCatalog π)
    (_A : PacketCoordinates B), B.OrdinaryDeterminants → StandardRange B →
    (∀ x, B.Presents x) → ∀ N : ℕ,
    (∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ → B.PairingBijection x) →
    (∀ (x : TableOcc B) c, B.C.arthurDim c = 1 → B.C.goodType (B.P x.key).group c →
      x.key.G.degree + 2 * B.C.dim c ≤ N → ∃ y, Pair c x y) ∧
    (∀ (y : TableOcc B) c, y.key.G.degree ≤ N → Multiset.replicate 2 c ≤ (B.P y.key).blocks →
      ∃ x, Pair c x y)

end Langlands.Endoscopy.CoTempered
