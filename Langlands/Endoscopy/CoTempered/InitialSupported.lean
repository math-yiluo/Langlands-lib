import Langlands.Endoscopy.CoTempered.InitialFamilyLines
import Langlands.Endoscopy.CoTempered.InitialIsolated

/-! # Exponent zero on families supporting the length-one class -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp Multiset
open scoped Classical

universe w t v k i g r o h l p a z

/-- Consequences of the one-step family rules on the full spectrum. -/
structure InitialSupported {W : Type w} {U : Type a} (S : DerivativeSystem.{w,z} W)
    (j : S.Rep ↪ U) (b : W) (F I : Module.End ℕ (U →₀ ℕ)) : Prop where
  pair : SinglePair S j I (replicate 2 (b,1))
  zero : InitialZero S j F b
  remove : ∀ σ, 2 ≤ (S.param σ).count (b,1) → ∃ t, single (j σ) 1 ≤ I (single (j t) 1)
  isolated : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
    ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) →
    InitialIsolatedSplit S j b F I t ∧ F (single (j σ) 1) = single (j t) 1

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]

/-- Induction agrees with the unitary operator on the family of `σ`. -/
structure InitialFamilyAt (T : JacquetTable B W) (b : W) (I : Module.End ℕ (TableIrr B →₀ ℕ))
    (σ : TableOcc B) where
  step : InitialUnitaryStep (T.familySpectrum σ) b
  agree : ∀ s : (T.familySpectrum σ).Rep, step.I (single s.val.code 1) = I (single s.val.code 1)

/-- The one-step data are needed where the class occurs or the induction is
nonzero. The isolated packet comparison is needed only for active induction. -/
def InitialSupportedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (b : W) (I : Module.End ℕ (TableIrr B →₀ ℕ)),
    (∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ) →
    (∀ σ : TableOcc B, (b,1) ∈ σ.param T.L ∨ I (single σ.code 1) ≠ 0 →
      Nonempty (InitialFamilyAt T b I σ)) →
    (∀ t : TableOcc B, InitialDiscrete T.system t → (∀ d, (b,d) ∉ t.param T.L) →
      I (single t.code 1) ≠ 0 → ∃ (D : InitialFamilyAt T b I t) (s : (T.familySpectrum t).Rep),
        s.val = t ∧ Nonempty (InitialPairPacket.{w,max t o,max (r+1) g v,h,l,p}
          (T.familySpectrum t).system (T.familySpectrum t).code b D.step.I s)) →
    InitialSupported T.system T.spectrum.code b (T.jac b 1) I

end Langlands.Endoscopy.CoTempered
