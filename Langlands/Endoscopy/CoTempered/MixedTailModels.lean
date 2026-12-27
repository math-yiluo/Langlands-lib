import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable
import Langlands.Endoscopy.CoTempered.StarJacquetAction
import Langlands.Endoscopy.CoTempered.MixedColumns

/-! # One standard family for all possible shortened tails -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open MixedTableScope
open scoped Classical
universe t v k i g r o w u a
set_option maxHeartbeats 4000000
namespace MixedTailModels
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (T : JacquetTable B W) (H : TableJacquetData B E W) (C : StarChain φ p)
    (τ : TableOcc B) (I : Module.End ℕ (TableIrr B →₀ ℕ))

/-- Data on the single tempered key of the shortened parameter and the
standard family with that key as its inducing packet. -/
structure Standard where
  y : Key K
  fiber : Fiber T.L τ.key
  F : MixedHead.Family B τ.key y
  agrees : Agrees (T := T) fiber F I
  family : τ.key.G.SameFamily y.G
  degree : y.G.degree = τ.key.G.degree + 2 * ((C.d-1) * H.rank C.ρ)
  infinitesimal : TableIrr B → Multiset (W × ℤ × ℕ)
  read : ∀ ξ : TableOcc B, infinitesimal ξ.code = initialStrings (ξ.param T.L)
  lengths : ∀ (ξ : TableOcc B) c n, (c,n) ∈ ξ.param T.L → 0 < n
  weights : ∀ (j : (B.packet τ.key).Occ) (π : B.S.Irr (B.P y).group),
    (F.standard j).factors π.val ≠ 0 → infinitesimal (tableFiber B (B.P y).group π) =
      initialStrings (τ.param T.L) + initialStrings {(C.ρ,C.d)} + initialStrings {(C.ρ,C.d-2)}
  covered : ∀ (j : (B.packet τ.key).Occ) (π : B.S.Irr (B.P y).group),
    (F.standard j).factors π.val ≠ 0 → (B.group y).Tempered π →
      ∃ ξ : TableOcc B, ξ.code = tableFiber B (B.P y).group π
  N : (B.packet τ.key).Occ → SmoothRep.{0,g,r} ℂ (B.group y).X
  θ : (B.group y).X ≃ₜ* (B.group y).X
  mvw : ∀ j, MVWExchange θ (N j) (F.standard j)
  negative : ∀ j (z : B.S.Irr (B.P y).group), (B.group y).Tempered z →
    ∀ f : ((B.group y).model z).representation.IntertwiningMap (N j).representation, f = 0

variable {T H C τ I}
/-- Inducing the negative segment through the shortened pairs, compared at
the single occurrence produced by the shortened induction. -/
structure Induction (S : Standard T H C τ I) (s : TableOcc B)
    (R : Module.End ℕ (TableIrr B →₀ ℕ)) (l : ℕ) where
  small : B.C.G
  step : H.levi s.code.1 (H.rank C.ρ) small ≠ none
  N₀ : SmoothRep.{0,g,r} ℂ (B.Y.group small).X
  induce : SmoothRep.{0,g,r} ℂ (B.Y.group small).X → SmoothRep.{0,g,r} ℂ (B.group S.y).X
  reciprocity : ∀ q, T.jac C.ρ C.d (atom s.code) = atom (tableFiber B small q) →
    ∃ f : ((B.Y.group small).model q).representation.IntertwiningMap N₀.representation, f ≠ 0
  transport : ∀ {U U' : SmoothRep.{0,g,r} ℂ (B.Y.group small).X}
    (j : U.representation.IntertwiningMap U'.representation), Function.Injective j →
    ∃ f : (induce U).representation.IntertwiningMap (induce U').representation, Function.Injective f
  realize : ∀ q z, (R ^ l) (atom (tableFiber B small q)) = atom (tableFiber B (B.P S.y).group z) →
    Nonempty (((B.group S.y).model z).representation.Equiv
      (induce ((B.Y.group small).model q)).representation)
  reorder : Nonempty ((induce N₀).representation.Equiv (S.N τ.occ).representation)
end MixedTailModels

/-- Derive the rank supports and positive columns of the even predecessor
from the actual route and one standard family with infinitesimal data. -/
def MixedTailModelsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E]
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (T : JacquetTable B W) (H : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum)
    (G : Index (Quadratic V)) (C : StarChain φ p) (σ : TableOcc B)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (Y : InitialBounded.Segment A.spectrum C.ρ C.d),
    MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,u,a} T H A G → H.Tower →
    (∀ τ : TableOcc B, JacquetBlocks.dim H.rank (τ.param T.L) = τ.key.G.degree) →
    A.mem σ → σ.param T.L = φ →
    (∀ (l : ℕ) (s b τ : A.spectrum.Rep), C.m = 2 + 2*l → (s.val.param T.L).count (C.ρ,C.d) = 2 →
      φ = b.val.param T.L + replicate C.m (C.ρ,C.d) →
      (Y.A ^ l) (atom s.val.code) = atom σ.code →
      (Y.B ^ l) (atom b.val.code) = atom τ.val.code → τ.val.param T.L = C.afterEven →
      ∃ S : MixedTailModels.Standard T H C τ.val I,
        Nonempty (MixedTailModels.Induction S s.val Y.B l)) →
    MixedBounded.Models T H A C σ I Y

#check MixedTailModelsStatement
end Langlands.Endoscopy.CoTempered
