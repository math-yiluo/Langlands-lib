import Langlands.Endoscopy.CoTempered.InitialPrevious

/-! # Centered inductions within a fixed classical family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Finsupp Multiset
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical

universe u g r i o w t v k a

/-- Keep the ambient operators and restrict the tempered occurrences to the family
and degree parity of the starting group. -/
def JacquetTable.familySpectrum {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    [DecidableEq W] (T : JacquetTable B W) (σ : TableOcc B) :
    JacquetSpectrum.{w,max t o,max (r+1) g v} W where
  Rep := {x : TableOcc B // σ.key.G.SameFamily x.key.G ∧
    σ.key.G.degree % 2 = x.key.G.degree % 2}
  param x := x.val.param T.L
  gen x := x.val.gen T.L
  U := TableIrr B
  code := ⟨fun x => x.val.code,fun _ _ he => Subtype.ext (T.code he)⟩
  jac := T.jac

/-- One-step data at exponent zero. The repeated induction identity is derived
using the packet pairing in the given family. -/
structure InitialUnitaryStep {W : Type w} (X : JacquetSpectrum.{w,v,a} W) (b : W) where
  I : Module.End ℕ (X.U →₀ ℕ)
  rule : UnitaryDerivative (X.jac b 1) I 2
  pair : SinglePair X.system X.code I (replicate 2 (b,1))
  reduced : ∀ t, ¬replicate 2 (b,1) ≤ X.param t → X.jac b 1 (single (X.code t) 1) = 0
  remove : ∀ t, replicate 2 (b,1) ≤ X.param t → ∃ s,
    single (X.code t) 1 ≤ I (single (X.code s) 1) ∧
    single (X.code s) 1 ≤ X.jac b 1 (single (X.code t) 1)

/-- The full table receives the preceding derivatives and highest derivative at
zero from single steps on each relevant family. -/
def InitialFamilyLinesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) {F : StarFactors.{u}}
    (base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F)
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)),
    BlockTraceCatalog B → (∀ x, B.Presents x) →
    (∀ x : TableOcc B, Function.Injective (B.packet x.key).pairing) →
    (∀ x : TableOcc B, ∃ e : StarCoordinates F x.key.G base,
      Nonempty (TemperedBlockLabels T.L basis x.key e)) →
    T.system.Criterion ∧ (∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ) ∧
    ((∀ (σ : TableOcc B) b d, 2 ≤ d → (b,d) ∈ σ.param T.L →
      Nonempty (SegmentPairLine (T.familySpectrum σ) b d)) →
      T.Previous ∧ ∀ σ, T.EvenPreviousAt σ) ∧
    (∀ b, (∀ σ : TableOcc B, (b,1) ∈ σ.param T.L →
      Nonempty (InitialUnitaryStep (T.familySpectrum σ) b)) →
      InitialZero T.system T.spectrum.code (T.jac b 1) b)

end Langlands.Endoscopy.CoTempered
