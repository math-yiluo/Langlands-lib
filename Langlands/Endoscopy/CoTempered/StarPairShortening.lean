import Langlands.Endoscopy.CoTempered.StarPairMultiplicity
import Langlands.Endoscopy.CoTempered.StarPairSegment
import Langlands.Endoscopy.Classification.LocalSystem

/-! # The shortened induction at the split even boundary -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Finsupp
open StarPairColumn JacquetBlocks
open scoped Classical
universe t v k i g r o a w

namespace StarPairShortening
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

/-- A presentation of the specified labels with actual induction multiplicities. -/
structure Data (O : J.Operators) (M : TableLabels B W) (A : Module.End ℕ (TableIrr B →₀ ℕ))
    (extra : Multiset (W × ℕ)) {x : Key K} (p : B.Presentation x) where
  src : MixedTable.Fiber M p.residual
  tgt : MixedTable.Fiber M x
  keep : ∀ j, M.label x (p.keep j) = M.label p.residual j
  insert : Finset.univ.val.map (fun z => M.label x (p.places (.inr z))) = extra
  mult : Multiplicities O A p

/-- At the split plane it suffices to know the unweighted packet identity. -/
def Plane (M : TableLabels B W) (I : Module.End ℕ (TableIrr B →₀ ℕ)) (ρ : W)
    (s : TableOcc B) : Prop :=
  ∃ y : TableOcc B, y.key.G = Index.splitEven 1 ∧ y.param M = Multiset.replicate 2 (ρ,1) ∧
    (∑ j : (B.packet s.key).Occ, I (single ({s with occ := j} : TableOcc B).code 1)) =
      ∑ j : (B.packet y.key).Occ, single ({y with occ := j} : TableOcc B).code 1

/-- The weight of a parameter is its standard degree. -/
def weight (rank : W → ℕ) : Multiset (W × ℕ) →+ ℕ where
  toFun := dim rank
  map_zero' := by simp [dim]
  map_add' := dim_add rank

/-- Local inputs for an insertion at a given source in the indicated degree range. -/
def Raise (O : J.Operators) (M : TableLabels B W) (I : Module.End ℕ (TableIrr B →₀ ℕ))
    (extra : Multiset (W × ℕ)) (s : TableOcc B) (bound : ℕ) : Prop :=
  ∃ x, ∃ p : B.Presentation x, p.residual = s.key ∧ x.G.degree ≤ bound ∧
    Nonempty (Data O M I extra p)

/-- The empty insertion acts by the identity. For positive remaining length
use the plane identity exactly where the presentation boundary excludes a line. -/
def Short (O : J.Operators) (M : TableLabels B W) (σ : TableOcc B) (rank : W → ℕ)
    (I : Module.End ℕ (TableIrr B →₀ ℕ)) (ρ : W) (d N : ℕ) : Prop :=
  ∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (rank ρ * (d - 2)) ≤ N →
    if d ≤ 2 then I (single s.code 1) = single s.code 1
    else if s.key.G = Index.splitEven 0 ∧ rank ρ * (d - 2) = 1 then Plane M I ρ s
    else Raise O M I (added ρ d 2) s N

end StarPairShortening
open StarPairShortening

/-- Derive the restriction law on shortened columns, including the
split plane and empty insertion. -/
def StarPairShorteningStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V)), L.PacketInput G →
    let B := L.table K
    ∀ {W : Type w} [DecidableEq W] (M : TableLabels B W)
      (code : Function.Injective (TableOcc.code (B := B)))
      (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (σ : TableOcc B),
    σ.key.G.SameFamily G → ∀ rank : W → ℕ, (∀ s : TableOcc B, dim rank (s.param M) = s.key.G.degree) →
    ∀ (I : Module.End ℕ (TableIrr B →₀ ℕ)) (ρ : W) (d : ℕ),
    Short (L.ops K) M σ rank I ρ d G.degree →
    InitialBounded.Within (starFamilySpectrum M code jac σ) I (added ρ d 2) (weight rank) G.degree

end Langlands.Endoscopy.CoTempered
