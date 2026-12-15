import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalScalarSpectrum
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountImage

/-! # Diagonal image for two segments from individual spectral bounds -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open Langlands.LocalFactor.Archimedean LeviTensor UniversalEnvelopingAlgebra
open Langlands.Classification.SegmentProductCuspidalEmbedding
open private pair_cases pair_sum from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealOrderedShiftReduction
attribute [local instance 100] LieRing.ofAssociativeRing

section Block
variable {l : ℕ} (X H : Block ℝ l) (k m : ℕ) (s : ℂ) (d : RealBlock)
local notation "b" => Complex.re (realSegmentComplexHead k s d)
local notation "t" => realDiscreteParameter d

/-- The raised block projects onto the original segment, and its tensors
have the two-string bound with the raised discrete parameter. -/
def RealDiagonalRaisedBlock : Prop :=
  realDiagonalPadding k s d = 0 ∧ RealBlockExteriorShift (k+1) m X H ∧
  ∃ (v : TranslationFrame l) (a : Fin l → ℂ),
    realSegmentBlockSpectrum k s d = realDiagonalShiftedSupport a s ∧
    RealSegmentCentralProjection (realPairedNormalizedCharacter v.perm v.invol a) (realBlockPairModule H)
      ((realBlockPairModule X).tensorProduct (v.pair (k+1) m)
        (fun _ _ h => (show (glReal l).IsPairTangent _ _ from h).1)) ∧
    ∀ (C : ModuleRep.{0,0,0} (glReal l).harishChandraPair) (c : ℕ × ℕ),
      RealDiagonalWeightBasis v.perm v.invol C m c →
      RealDiagonalTensorSpectrum X s C (k+1) m b (t+m) c 0

/-- The unchanged block has its specified central character and the padded
spectral estimate for every bounded coefficient in one fixed frame. -/
def RealDiagonalFixedBlock : Prop :=
  ∃ (v : TranslationFrame l) (a : Fin l → ℂ),
    realSegmentBlockSpectrum k s d = realDiagonalShiftedSupport a s ∧
    (∀ (z : (glReal l).envelopingCenter) y, lift ℂ (realBlockPairModule X).lieAction z.val y =
      realPairedNormalizedCharacter v.perm v.invol a z • y) ∧
    ∀ (C : ModuleRep.{0,0,0} (glReal l).harishChandraPair) (m : ℕ) (c : ℕ × ℕ),
      RealDiagonalWeightBasis v.perm v.invol C m c →
      RealDiagonalTensorSpectrum X s C (k+1) m b t c (realDiagonalPadding k s d)
end Block

variable (n k : Fin 2 → ℕ) (π J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ)
  (d : Fin 2 → RealBlock) (i j : Fin 2) (m : ℕ)
local notation "B" => segmentBlockShape n k
local notation "b" => fun a => Complex.re (realSegmentComplexHead (k a) (x a) (d a))
local notation "t" => fun a => realDiscreteParameter (d a)

/-- The single raised block and its fixed partner give both the embedding
condition and the diagonal image for the two-segment translation. -/
def RealDiagonalSegmentImageStatement : Prop :=
  (∀ a, IsRealUnitaryDiscreteBlock (d a)) → i ≠ j → π j = J j →
  0 ≤ (t) j → (t) j ≤ (t) i → |(b) i - (b) j| ≤ (t) i - (t) j →
  RealDiagonalRaisedBlock (π i) (J i) (k i) m (x i) (d i) →
  RealDiagonalFixedBlock (π j) (k j) (x j) (d j) →
  RealBlockExteriorShift (k i + 1) m (π i) (J i) ∧
    RealExteriorDiagonalImage π J x (k i + 1) m (realSegmentExponentSupport k x d)

theorem realDiagonalSegmentImage : RealDiagonalSegmentImageStatement n k π J x d i j m := by
  rintro hd hij he ht ht' hb ⟨hpad,hshift,v,a,ha,hp,hP⟩ ⟨w,y,hy,hq,hQ⟩
  let u : TranslationFrame (∑ a, (k a + 1) * (n a + 1)) := ⟨Equiv.refl _,fun _ => rfl⟩
  have hsum := (realSegmentExponentSupport_sum k x d hd).trans
    (pair_sum i j hij (fun a => realSegmentBlockSpectrum (k a) (x a) (d a)))
  refine ⟨hshift,realDiagonalCountImage π J x i j u (k i+1) m v _ v.perm v.invol a w.perm w.invol y
    (k j+1) ((b) i) ((b) j) ((t) i) ((t) j) (realDiagonalPadding (k j) (x j) (d j)) hij
    (pair_cases i j hij) he (hsum.trans (congrArg₂ (· + ·) ha hy)) hp hq
    (Nat.succ_pos _) (Nat.succ_pos _) ht ht' hb ?_ ?_ ?_⟩
  · have hi := realDiagonalStrings_block (k i) (x i) (d i)
    rw [hpad,add_zero] at hi
    rw [hsum,Multiset.map_add,add_assoc,hi,realDiagonalStrings_block]
  · refine realDiagonalCountTransfer π x i j u (k i+1) m i _ _ _ _ hij (Or.inl rfl) ?_
    apply realDiagonalBlockTest_of_spectrum B i u (k i+1) m π x
    exact fun c => hP _ c (realDiagonalCountBasis B i u (k i+1) m c v.perm v.invol)
  · refine realDiagonalCountTransfer π x i j u (k i+1) m j _ _ _ _ hij (Or.inr rfl) ?_
    apply realDiagonalBlockTest_of_spectrum B j u (k i+1) m π x
    exact fun c => hQ _ m c (realDiagonalCountBasis B j u (k i+1) m c w.perm w.invol)

#check RealDiagonalRaisedBlock
#check RealDiagonalFixedBlock
#check RealDiagonalSegmentImageStatement
end Langlands.NormalizedIntertwining.Archimedean
