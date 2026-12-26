import Langlands.Endoscopy.CoTempered.InitialTower
import Langlands.Endoscopy.CoTempered.InitialZero

/-! # Recovering the exponent-zero comparison from packet branching -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Multiset GeneralLinear
open Finsupp (single)
open scoped Classical
universe t v k i g r o w u l a h j p
set_option maxHeartbeats 2200000

namespace InitialPackets

/-- The weighted branching identity for one pair addition, with the
identification of the old generators in the two component groups. -/
structure Row {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,l,a} W) (b : W)
    (I : Module.End ℕ (X.U →₀ ℕ)) where
  C : Type h
  D : Type h
  [old : AddCommGroup C]
  [new : AddCommGroup D]
  [finite : Finite C]
  L : PairedPacket.{l,h,j} X.Rep C
  P : PairedPacket.{a,h,p} X.U D
  q : C →+ D
  injective : Function.Injective L.pairing
  simple : P.MultiplicityFree
  branch : L.Branching P q (fun t => DerivativeRank.toComplex (I (single (X.code t) 1)))
  occ : P.Occ → X.Rep
  code : ∀ y, P.label y = X.code (occ y)
  param : ∀ x y, X.param (occ y) = X.param (L.label x) + replicate 2 (b,1)
  gen : ∀ x c e, (c,e) ∈ X.param (L.label x) → ∃ z, L.pairing x z = X.gen (L.label x) c e ∧
    ∀ y, P.pairing y (q z) = X.gen (occ y) c e


/-- The two sides of branching are needed in different degree ranges.
Recognition applies to the residual classes of the untwisted Jacquet module. -/
structure Inputs {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] {J : TableJacquetData B E W}
    (T : JacquetTable B W) (Q : InitialTower.System J) (b : W) : Prop where
  fromSource : ∀ s : TableOcc B, Q.useAt b s.key.G → s.key.G.degree + 2 * J.rank b ≤ Q.cap →
    ∃ R : Row.{w,max t o,max (g+1) (r+1) v,h,j,p} T.spectrum b (Q.A b),
      letI := R.old
      ∃ x, R.L.label x = s
  atTarget : ∀ s : TableOcc B, Q.useAt b s.key.G → replicate 2 (b,1) ≤ s.param T.L →
    ∃ R : Row.{w,max t o,max (g+1) (r+1) v,h,j,p} T.spectrum b (Q.A b),
      letI := R.new
      ∃ y, R.occ y = s
  recognize : ∀ s : TableOcc B, Q.useAt b s.key.G → ∀ q : TableIrr B,
    single q 1 ≤ T.jac b 1 (single s.code 1) → ∃ t : TableOcc B, t.code = q
  unitary : ∀ s : TableOcc B, Q.useAt b s.key.G → s.key.G.degree + 2 * J.rank b ≤ Q.cap →
    ∀ H L, J.levi H (J.rank b) s.code.1 = some L →
      IsUnitarizable (L.induced (J.seg b 1) s.code.2).representation

end InitialPackets

/-- Transfer the exponent-zero calculation to every eligible family of
the table, identifying the positive and negative operators only at zero. -/
def InitialPacketsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] (F : LocalFieldData E),
    letI := F.topology
    ∀ {W : Type w} [DecidableEq W] {J : TableJacquetData B E W}
      (T : JacquetTable B W) (Q : InitialTower.System J) (b : W)
      (R : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (J.rank b) E))
      (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
      (∀ x : TableOcc B, x.key.G.degree ≤ Q.cap) →
      J.Actual N → N b 1 = T.jac b 1 → J.ActualInduction b 1 (Q.A b) →
      J.FiniteInduction b 1 → 0 < J.rank b → (J.seg b 1).IsIrreducible →
      IsSupercuspidal (J.seg b 1).representation →
      R.IsIrreducible → Nonempty (R.representation.Equiv (J.seg b 1).representation) →
      J.ZeroSeries b R → (∀ H H' L, J.levi H (J.rank b) H' = some L → L.LiftConditions) →
      InitialPackets.Inputs.{t,v,k,i,g,r,o,w,u,h,j,p} T Q b →
      ∀ x : TableOcc B, (InitialTower.data Q b).eligible x.code →
        InitialCut.Full (T.familySpectrum x) b (InitialTower.data Q b)

end Langlands.Endoscopy.CoTempered
