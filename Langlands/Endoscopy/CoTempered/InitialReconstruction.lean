import Langlands.Endoscopy.CoTempered.InitialTower
import Langlands.Endoscopy.CoTempered.InitialTranspositions
import Langlands.Endoscopy.CoTempered.InitialZeroTail

/-! # Reconstructing the initial branch from local induction data -/

noncomputable section
set_option maxHeartbeats 2400000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR ECR.NegativePacking Packet Finsupp
open InitialLanglands
open scoped Classical

universe g r i o w t v k l u h j p z
namespace InitialReconstruction
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (R : InitialTower.System J)

/-- Degree restriction on the exponent-zero operator. -/
def kept (b : W) := InitialCut.retained (InitialTower.data R b)

/-- A realization of the induction with first exponent `-(i+1)`. -/
structure Front (q a : TableIrr B) (b : W) (i : ℕ)
    (X : SmoothRep.{0,g,max g r} ℂ (B.Y.group q.1).X) where
  m : HalfMultisegment Λ
  L : S.Induced (B.Y.group q.1) (B.Y.group a.1) (S.opposite m)
  tail : List (W × ℤ × ℕ)
  order : List.ofFn (reflect S f ∘ L.seg) = halfPoint b (2*i+3) :: tail
  stages : X.representation.Equiv (L.ind a.2)

/-- Realizations of the ordered word and its rearrangements. At the packed
end, only the smaller nested data enter, with full induction at zero. -/
structure Word (q a : TableIrr B) (b : W) (m y : ℕ) where
  D : Family.{g,max g r} (B.Y.group q.1)
  products : InitialTranspositions.Models D
  front : ∀ i t, Nontrivial (D 0 ((i+1,i+1) :: t)) →
    Nonempty (Front S f q a b i (D 0 ((i+1,i+1) :: t)))
  project : letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
            JacquetProjection.Data q.2 (ascentJacquet N b m y (single q 1)) a
              (D 0 (word (JacquetOccurrence.orders m y) (y+1)))
  packed : (0 < y → 0 < m) → ∀ M (x : TableOcc B), Standard S a M x.code →
    InitialNested.Nested M → Nonempty (InitialZeroTail.Data S f (B.Y.group q.1)
      (D (InitialPacking.endpoints m y) []) a x.code (R.A b) b (m - if 0 < y then 1 else 0) y M)

/-- Jacquet and packet comparisons, full untruncated induction on relevant
lines, and local induction in stages along actual Jacquet routes. -/
structure Inputs : Prop where
  twice : ∀ ρ, f (S.dual (S.dual ρ)) = f ρ
  mvw : InitialMVW.Inputs S B
  admissible : TableAdmissible B
  actual : J.Actual N
  moves : InitialMoves.Inputs S f J
  runs : ∀ b, ∃ L : JacquetRun T b, L.U.symm = U.symm ∧ ∀ d, 2 ≤ d → L.N d = N b d
  preserve : ∀ x, (U.symm x).1 = x.1
  supported : ∀ σ : TableOcc B, Supported S (U.symm σ.code)
  fixed : ∀ σ : TableOcc B, InitialDiscrete T.system σ → U.symm σ.code = σ.code
  absent : ∀ σ : TableOcc B, InitialReduced T.system σ →
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,z} T.L σ T.jac
  separate : ∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ
  segment : ∀ (σ : TableOcc B) b d, 2 ≤ d → (b,d) ∈ σ.param T.L →
    Nonempty (InitialBounded.Segment (T.familySpectrum σ) b d)
  odd : ∀ (σ : TableOcc B), InitialReduced T.system σ → ∀ b d,
    (b,1) ∈ T.system.param σ → (b,d) ∈ T.system.param σ → Odd d
  zero : ∀ (σ : TableOcc B), InitialReduced T.system σ → ∀ b,
    2 ≤ (T.system.param σ).count (b,1) → AubertDerivative U (N b 1) (T.jac b 1)
  line : ∀ (σ : TableOcc B) b, (b,1) ∈ σ.param T.L →
    InitialCut.Line.{w,t,v,k,i,g,r,o,h,j,p} T b (InitialTower.data R b)
  levi : InitialTower.StandardLevi B S
  models : ∀ (σ τ : TableOcc B) b m y, InitialReduced T.system σ → InitialReduced T.system τ →
    (b,1) ∈ T.system.param σ → (T.system.param τ).count (b,1) ≤ 1 → 0 < m + y →
    (N b 1 ^ (m+1)) (single (U.symm σ.code) 1) = 0 →
    ascentJacquet N b m y (single (U.symm σ.code) 1) (U.symm τ.code) ≠ 0 →
    J.Reaches b (U.symm σ.code).1 (m+y) (U.symm τ.code).1 →
    Nonempty (Word S f N R (U.symm σ.code) (U.symm τ.code) b m y)

end InitialReconstruction

/-- All positive segments start at zero, and both the initial branch data
and commutation at exponent zero pass to the retained operators. -/
def InitialReconstructionStatement : Prop :=
  JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {f : Λ → W}
    {T : JacquetTable B W} {U : Equiv.Perm (TableIrr B)}
    {N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)} {R : InitialTower.System J},
    InitialReconstruction.Inputs.{g,r,i,o,w,t,v,k,l,u,h,j,p,z} S f T U N R →
    (∀ σ : TableOcc B, InitialReduced T.system σ → InitialNested.At S (U.symm σ.code)) ∧
    InitialBranch.Inputs.{g,r,i,o,w,t,v,k,l,h,j,p,z} S f T U N (InitialReconstruction.kept R) ∧
    ∀ b, AubertDerivative U (R.A b) (R.A b) →
      AubertDerivative U (InitialReconstruction.kept R b) (InitialReconstruction.kept R b)

end Langlands.Endoscopy.CoTempered
