import Langlands.Endoscopy.CoTempered.InitialPacking

/-! # Common endpoint of the positive segments in the initial case -/

noncomputable section
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp InitialLanglands
open scoped Classical

universe g r i o w t v k l
namespace InitialNested
variable {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
  {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
  (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))
  (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ))

/-- Each segment has lower endpoint zero. Its midpoint is stored doubled. -/
def Nested (M : HalfMultisegment Λ) : Prop :=
  ∀ s ∈ M, s.mid + 1 = ((s.len : ℕ) : ℤ)

/-- Shape of all the positive standard data over a given class. -/
def At (q : TableIrr B) : Prop :=
  ∀ M (t : TableOcc B), Standard S q M t.code → Nested M

/-- The extra Jacquet hypotheses for stripping a repeated length-one block
are confined to lines with such repetition. -/
structure Inputs : Prop where
  criterion : T.system.Criterion
  odd : ∀ (σ : TableOcc B), InitialReduced T.system σ → ∀ b d,
    (b,1) ∈ T.system.param σ → (b,d) ∈ T.system.param σ → Odd d
  strip : ∀ (σ : TableOcc B), InitialReduced T.system σ → ∀ b,
    2 ≤ (T.system.param σ).count (b,1) →
    InitialZero T.system T.spectrum.code (T.jac b 1) b ∧
    AubertDerivative A (T.jac b 1) (N b 1)
  absent : ∀ (σ : TableOcc B), InitialReduced T.system σ → ∀ b, JacquetOccurrence.Outside T b σ
  pair : ∀ (σ : TableOcc B) b, (b,1) ∈ T.system.param σ → ∀ t,
    PairRestriction T.system T.spectrum.code t (I b) (Multiset.replicate 2 (b,1))
  models : ∀ (σ τ : TableOcc B) b k y, InitialReduced T.system σ → InitialReduced T.system τ →
    (b,1) ∈ T.system.param σ → (∀ d, (b,d) ∈ T.system.param σ → Odd d) →
    (T.system.param τ).count (b,1) ≤ 1 → 0 < k + y →
    (N b 1 ^ (k+1)) (single (A σ.code) 1) = 0 →
    ascentJacquet N b k y (single (A σ.code) 1) (A τ.code) ≠ 0 →
    At S (A τ.code) → Nonempty (InitialPacking.Models S f N I (A σ.code) (A τ.code) b k y)

end InitialNested

/-- It suffices to pack against smaller standard modules with nested segments. -/
def InitialNestedStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (T : JacquetTable B W) (A : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ)),
    JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} → Comparison S f B →
    (∀ x : TableOcc B, Supported S (A x.code)) →
    (∀ x : TableOcc B, InitialDiscrete T.system x → A x.code = x.code) →
    (∀ b d, 2 ≤ d → ∀ p q, T.jac b d (single p 1) q = N b d (single (A p) 1) (A q)) →
    InitialNested.Inputs S f T A N I →
    (∀ σ : TableOcc B, InitialReduced T.system σ → InitialNested.At S (A σ.code)) ∧
    InitialPacking.Inputs S f N I T A

end Langlands.Endoscopy.CoTempered
