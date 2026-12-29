import Langlands.Endoscopy.CoTempered.InitialPairKeys
import Langlands.Endoscopy.CoTempered.InitialPairNames
import Langlands.Endoscopy.CoTempered.StarHeadPacket

/-! # Presentation rows for a fixed tempered label -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind GeneralLinear InitialPairKeys
open scoped Classical
universe t v k i g r o s a w u

namespace InitialPairRows
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {E : Type u} [Field E] [TopologicalSpace E] {n : ℕ}
    {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}

/-- Comparison on the one-factor presentations of the given catalog block. -/
def Charts (D : TableJacquetData B E W) (O : J.Operators)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (c : B.C.Block) : Prop :=
  ∀ x y : TableOcc B, Pair c x y → ∀ p : B.Presentation y.key,
    p.residual = x.key → p.t = 1 → (∀ j, p.gl j = c) →
    ∃ L, D.levi (B.P y.key).group n (B.P p.residual).group = some L ∧ StarPairColumn.Models O p L S

/-- The key change together with the two possible endpoint calculations. -/
structure Row (D : TableJacquetData B E W) (M : TableLabels B W) (O : J.Operators)
    (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (c : B.C.Block)
    (z : W × ℕ) (x y : TableOcc B) : Prop where
  pair : Pair c x y
  ordinary : (x.key.G = Index.splitEven 0 → n ≠ 1) →
    ∃ p : B.Presentation y.key, p.residual = x.key ∧ p.t = 1 ∧ (∀ j, p.gl j = c) ∧
      StarHeadPacket.Presents D M O S (Multiset.replicate 2 z) p
  plane : x.key.G = Index.splitEven 0 → n = 1 →
    y.key.G = Index.splitEven 1 ∧ y.param M = Multiset.replicate 2 z

end InitialPairRows
open InitialPairRows

/-- Use a position at any tempered key to specify the desired label.
For removal, the multiplicity test takes place in the labeled multiset. -/
def InitialPairRowsStatement : Prop :=
  StarCatalogKeyStatement.{t,v,k,i,g,max g r,o,s} → StarBlockAssemblyStatement.{t} →
  DirectSumLStatement.{t} → ParityMatrixStatement.{t} → IndexParameterStatement.{t} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {Y : Type s} [Group Y] [TopologicalSpace Y]
    {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)} (_C : B.TensorCatalog π)
    (_A : PacketCoordinates B), B.OrdinaryDeterminants → StandardRange B →
    (∀ x, B.Presents x) → ∀ N : ℕ,
    (∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ → B.PairingBijection x) →
    ∀ {W : Type w} [DecidableEq W] {E : Type u} [Field E] [TopologicalSpace E]
      {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B} (O : J.Operators)
      (D : TableJacquetData B E W) (M : TableLabels B W) (t₀ : Key K) (j : (B.P t₀).I)
      (b : W) (d n : ℕ) (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)),
      let c := (B.P t₀).block j
      InitialPairNames.Names M D.rank → t₀.G.Tempered t₀.ψ → M.label t₀ j = (b,d) →
      n = D.rank b * d → Charts D O S c →
      (∀ x : TableOcc B, B.C.goodType (B.P x.key).group c → x.key.G.degree + 2 * n ≤ N →
        ∃ y : TableOcc B, y.key.G.degree ≤ N ∧ Row D M O S c (b,d) x y) ∧
      (∀ y : TableOcc B, y.key.G.degree ≤ N → Multiset.replicate 2 (b,d) ≤ y.param M →
        ∃ x, Row D M O S c (b,d) x y)

end Langlands.Endoscopy.CoTempered
