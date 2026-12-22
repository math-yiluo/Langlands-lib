import Langlands.Endoscopy.CoTempered.InitialLanglands
import Langlands.Endoscopy.CoTempered.JacquetPacking
import Langlands.Endoscopy.CoTempered.JacquetProjection

/-! # Packing the negative Jacquet word in the initial case -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR ECR.NegativePacking Finsupp InitialLanglands
open scoped Classical

universe g r i o w t v k l
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
  {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)

namespace InitialPacking

/-- The zero singletons left for unitary induction, and the optional segment
from zero to the last negative exponent. -/
def endpoints (k y : ℕ) : Multiset ℕ :=
  if 0 < y then Multiset.replicate (k-1) 0 + {y} else Multiset.replicate k 0

/-- Maps on the entire packed induction, with residual classes in the support
of the unitary induction. The family has zero common kernel. -/
structure Ordered (G : LocalGroup.{g}) (P : SmoothRep.{0,g,max g r} ℂ G.X)
    (J : TableIrr B →₀ ℕ) (b : W) (y : ℕ) (M : HalfMultisegment Λ) where
  M' : HalfMultisegment Λ
  insert : Insert f b y M M'
  size : ℕ
  x : Fin size → TableIrr B
  hit : ∀ j, J (x j) ≠ 0
  L : ∀ j, S.Induced G (B.Y.group (x j).1) (S.opposite M')
  sorted : ∀ j, Monotone (fun i => ((L j).seg i).mid)
  maps : ∀ j, P.representation.IntertwiningMap ((L j).ind (x j).2)
  separate : ∀ z, (∀ j, maps j z = 0) → z = 0

variable (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ))

/-- Induction in stages for the ordered word, adjacent transpositions and
comparison of the resulting segment induction with ordered inductions. -/
structure Models (q p : TableIrr B) (b : W) (k y : ℕ) where
  D : Family.{g,max g r} (B.Y.group q.1)
  exchange : Transpositions D
  leading : ∀ i t, Occurs q.2 (D 0 ((i+1,i+1) :: t)) → N b (2*i+3) (single q 1) ≠ 0
  project : letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
            JacquetProjection.Data q.2 (ascentJacquet N b k y (single q 1)) p
              (D 0 (word (JacquetOccurrence.orders k y) (y+1)))
  order : (0 < y → 0 < k) → ∀ M (t : TableOcc B), Standard S p M t.code →
    S.Embeds (H := B.Y.group p.1) (K := B.Y.group t.code.1) p.2 M t.code.2 →
    Nonempty (Ordered S f (B.Y.group q.1) (D (endpoints k y) [])
      ((I b ^ (k - if 0 < y then 1 else 0)) (single t.code 1)) b y M)

variable [DecidableEq W] (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))

/-- Jacquet and unitary support on the lines entering the reconstruction. -/
structure Inputs : Prop where
  absent : ∀ (σ : TableOcc B), InitialReduced T.system σ → ∀ b, JacquetOccurrence.Outside T b σ
  pair : ∀ (σ : TableOcc B) b, (b,1) ∈ T.system.param σ → ∀ t,
    PairRestriction T.system T.spectrum.code t (I b) (Multiset.replicate 2 (b,1))
  models : ∀ (σ τ : TableOcc B) b k y, InitialReduced T.system σ → InitialReduced T.system τ →
    (b,1) ∈ T.system.param σ → (∀ d, (b,d) ∈ T.system.param σ → Odd d) →
    (T.system.param τ).count (b,1) ≤ 1 → 0 < k + y →
    (N b 1 ^ (k+1)) (single (A σ.code) 1) = 0 →
    ascentJacquet N b k y (single (A σ.code) 1) (A τ.code) ≠ 0 →
    Nonempty (Models S f N I (A σ.code) (A τ.code) b k y)

end InitialPacking

/-- Recover the one-line embedding required by the initial standard data. -/
def InitialPackingStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ)),
    JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} → Comparison S f B →
    (∀ x : TableOcc B, Supported S (A x.code)) →
    (∀ x : TableOcc B, InitialDiscrete T.system x → A x.code = x.code) →
    (∀ b d, 2 ≤ d → ∀ p q, T.jac b d (single p 1) q = N b d (single (A p) 1) (A q)) →
    InitialPacking.Inputs S f N I T A → InitialDualModels S f T A N I

end Langlands.Endoscopy.CoTempered
