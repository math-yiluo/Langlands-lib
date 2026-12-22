import Langlands.Endoscopy.CoTempered.InitialSupported

/-! # One-pair comparisons on a bounded packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp Multiset
open scoped Classical

universe w t v k i g r o h l p a z

namespace InitialBounded

/-- The restriction law on those inputs for which the target parameter fits. -/
def Within {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W)
    (A : Module.End ℕ (X.U →₀ ℕ)) (extra : Multiset (W × ℕ))
    (weight : Multiset (W × ℕ) →+ ℕ) (cap : ℕ) : Prop :=
  ∀ r, weight (X.param r + extra) ≤ cap → PairRestriction X.system X.code r A extra

/-- The derivative identity uses full operators. Only the one-step comparisons
for targets within the bound use packet labels. -/
structure Segment {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W)
    (b : W) (d : ℕ) where
  A : Module.End ℕ (X.U →₀ ℕ)
  L : Module.End ℕ (X.U →₀ ℕ)
  R : Module.End ℕ (X.U →₀ ℕ)
  B : Module.End ℕ (X.U →₀ ℕ)
  pair : PairDerivative (X.jac b d) A L R B
  faithful : ∀ x, B x = 0 → x = 0
  weight : Multiset (W × ℕ) →+ ℕ
  cap : ℕ
  bound : ∀ σ, weight (X.param σ) ≤ cap
  shrink : weight (JacquetBlocks.added b d 2) ≤ weight (replicate 2 (b,d))
  source : Within X A (replicate 2 (b,d)) weight cap
  simple : ∀ r, weight (X.param r + replicate 2 (b,d)) ≤ cap → ∀ u, A (single (X.code r) 1) u ≤ 1
  shortened : Within X B (JacquetBlocks.added b d 2) weight cap
  remove : ∀ σ, 2 ≤ (X.param σ).count (b,d) → ∃ r,
    weight (X.param r + replicate 2 (b,d)) ≤ cap ∧ single (X.code σ) 1 ≤ A (single (X.code r) 1)
  first : ∀ σ, (X.param σ).count (b,d) = 2 → X.jac b d (single (X.code σ) 1) ≠ 0
  cuspidal : ∃ G, CuspidalDerivative (X.jac b d) G

/-- At zero, `A` is the full induction and `I` the operator retained on the
table. They agree whenever the latter column is active or the former has
a constituent in the specified packet family. -/
structure Unitary {W : Type w} [DecidableEq W] (X : JacquetSpectrum.{w,v,a} W)
    (b : W) (I : Module.End ℕ (X.U →₀ ℕ)) where
  A : Module.End ℕ (X.U →₀ ℕ)
  rule : UnitaryDerivative (X.jac b 1) A 2
  pair : SinglePair X.system X.code I (replicate 2 (b,1))
  agree : ∀ t, I (single (X.code t) 1) ≠ 0 ∨
    (∃ σ, single (X.code σ) 1 ≤ A (single (X.code t) 1)) →
    A (single (X.code t) 1) = I (single (X.code t) 1)
  reduced : ∀ t, ¬replicate 2 (b,1) ≤ X.param t → X.jac b 1 (single (X.code t) 1) = 0
  remove : ∀ t, replicate 2 (b,1) ≤ X.param t → ∃ s,
    single (X.code t) 1 ≤ I (single (X.code s) 1) ∧
    single (X.code s) 1 ≤ X.jac b 1 (single (X.code t) 1)

end InitialBounded

open InitialBounded

/-- Preceding derivatives and the exponent-zero comparison from bounded
single-pair rules within each family of the table. -/
def InitialBoundedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W] (T : JacquetTable B W),
    (∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ) →
    ((∀ (σ : TableOcc B) b d, 2 ≤ d → (b,d) ∈ σ.param T.L →
      Nonempty (Segment (T.familySpectrum σ) b d)) → T.Previous ∧ ∀ σ, T.EvenPreviousAt σ) ∧
    ∀ b (I : Module.End ℕ (TableIrr B →₀ ℕ)),
      (∀ σ : TableOcc B, (b,1) ∈ σ.param T.L ∨ I (single σ.code 1) ≠ 0 →
        Nonempty (Unitary (T.familySpectrum σ) b I)) →
      (∀ t : TableOcc B, InitialDiscrete T.system t → (∀ d, (b,d) ∉ t.param T.L) →
        I (single t.code 1) ≠ 0 → ∃ (D : Unitary (T.familySpectrum t) b I) (s : (T.familySpectrum t).Rep),
          s.val = t ∧ Nonempty (InitialPairPacket.{w,max t o,max (r+1) g v,h,l,p}
            (T.familySpectrum t).system (T.familySpectrum t).code b D.A s)) →
      InitialSupported T.system T.spectrum.code b (T.jac b 1) I

end Langlands.Endoscopy.CoTempered
