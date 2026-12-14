import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExtremalComplexStrings
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleBlockEmbedding
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorPointReduction

/-! # The retained character in both orders of real segment induction -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.LocalFactor.Archimedean LeviTensor
open Langlands.Classification.SegmentProductCuspidalEmbedding
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N M : ℕ}

/-- An irreducible central summand at the parameter `lam`, in coordinates
where reversal pairs the basis vectors. -/
def RealExteriorProjectionAt (p m : ℕ) (lam : Fin M → ℂ)
    (X : ModuleRep.{0,0,0} (glReal N).harishChandraPair) : Prop :=
  ∃ (e : N = M) (A : ModuleRep.{0,0,0} (glReal M).harishChandraPair),
    IsIrreducibleGKModule A.groupAction A.lieAction ∧
    RealSegmentCentralProjection (realPairedNormalizedCharacter Fin.revPerm Fin.rev_involutive lam) A
      ((show ModuleRep.{0,0,0} (glReal M).harishChandraPair from e ▸ X).tensorProduct
        (realTranslationTensorPair M p m Fin.revPerm Fin.rev_involutive)
        (fun _ _ h => (show (glReal M).IsPairTangent _ _ from h).1))

section
variable {B : BlockShape N} (J : Blocks ℝ B) (x : Fin B.length → ℂ) (σ : Equiv.Perm (Fin B.length))

/-- Simultaneous block shifts and a projected summand for their product. -/
def RealExteriorShiftAt (p m : ℕ) (lam : Fin M → ℂ) : Prop :=
  ∃ (π : Blocks ℝ B) (q : Fin B.length → ℕ),
    (∑ i, q i) = p ∧ (∀ i, RealBlockExteriorShift (q i) m (π i) (J i)) ∧
    (∃ f : InducedMap (permutedBlocks (B := B) σ π) (permutedParameter (B := B) σ x) π x,
      Function.Injective f.val) ∧
    RealExteriorProjectionAt p m lam (realInducedPairModule π x)

theorem realExteriorSwapData_of_support {p m : ℕ} {lam : Fin M → ℂ} {l : List ℂ}
    (hs : RealInducedSupportCharacter J x l)
    (hs' : RealInducedSupportCharacter (permutedBlocks (B := B) σ J) (permutedParameter (B := B) σ x) l)
    (hl : (l : Multiset ℂ) = ∑ i, ({lam i} : Multiset ℂ))
    (h : RealExteriorShiftAt J x σ p m lam) : RealExteriorSwapData J x σ := by
  obtain ⟨π,q,rfl,hq,hf,rfl,A,hA,hp⟩ := h
  choose v hv using fun i => (hq i).embedding
  have hl' : l.Perm (List.ofFn lam) := by
    rw [← Multiset.coe_eq_coe, ofFn_multiset_eq_sum]
    exact hl
  exact ⟨π,⟨Fin.revPerm,Fin.rev_involutive⟩,v,q,m,_,A,hv,hf,hp,hA,
    hs' Fin.revPerm Fin.rev_involutive lam hl',hs Fin.revPerm Fin.rev_involutive lam hl'⟩
end

theorem realSegmentBlockSpectrum_two {n : ℕ} {δ : Block ℝ (n+1)} {d : RealBlock}
    (hd : IsRealLanglandsParameter δ [d]) (hn : n = 1) (k : ℕ) (x : ℂ) :
    realSegmentBlockSpectrum k x d =
      realSegmentComplexString (k+1) (realSegmentComplexHead k x d + realDiscreteParameter d) +
      realSegmentComplexString (k+1) (realSegmentComplexHead k x d - realDiscreteParameter d) := by
  have hr := (RealCartanBlockLayout.realRank_singleton d).symm.trans hd.1
  rw [hn] at hr
  cases d with
  | character c => exact absurd hr (by change ¬(1 : ℕ) = 1 + 1; decide)
  | induced c => simp [realSegmentBlockSpectrum, realDiscreteParameter]

theorem realSegmentBlockSpectrum_one {n : ℕ} {δ : Block ℝ (n+1)} {d : RealBlock}
    (hd : IsRealLanglandsParameter δ [d]) (hn : n = 0) (k : ℕ) (x : ℂ) :
    realSegmentBlockSpectrum k x d = realSegmentComplexString (k+1) (realSegmentComplexHead k x d) := by
  have hr := (RealCartanBlockLayout.realRank_singleton d).symm.trans hd.1
  rw [hn] at hr
  cases d with
  | character c => rfl
  | induced c => exact absurd hr (by change ¬(2 : ℕ) = 0 + 1; decide)

variable (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
  (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (d : Fin 2 → RealBlock)
  (i j : Fin 2)
local notation "b" => realSegmentComplexHead (k i) (x i) (d i)
local notation "b'" => realSegmentComplexHead (k j) (x j) (d j)
local notation "t" => realDiscreteParameter (d i)
local notation "u" => realDiscreteParameter (d j)
local notation "Shift" => RealExteriorShiftAt (B := segmentBlockShape n k) J x swapBlocks

/-- Shift the rank-two discrete series indexed by `i`. The second block may
be another discrete series of rank two or a real character. -/
def RealOrderedExteriorShift : Prop :=
  (n j = 1 ∧ ∃ (both : Bool) (m : ℕ), Shift (PairTranslation.degree (k i+1) (k j+1) both) m
    (PairTranslation.parameter (k i).succ_pos (k j).succ_pos both m b b' t u)) ∨
  (n j = 0 ∧ ∃ m : ℕ, Shift (k i+1) m
    (MixedTranslation.parameter (k i).succ_pos (k j).succ_pos m b b' t))

/-- Identification of the projected character in both orders, and the
resulting exterior swap data, for either labeling of the two segments. -/
def RealExteriorSwapSpectrumStatement : Prop :=
  (∀ a, (δ a).IsIrreducibleAdmissible) →
  (∀ a, IsRealLanglandsParameter (δ a) [d a]) → (∀ a, IsRealUnitaryDiscreteBlock (d a)) →
  (∀ a, IsSegmentQuotient (J a) (δ a) (k a) (n a).succ_pos rfl (-(k a : ℝ) / 2)) →
  i ≠ j → n i = 1 → RealOrderedExteriorShift n k J x d i j →
  RealExteriorSwapData (B := segmentBlockShape n k) J x swapBlocks

theorem realExteriorSwapSpectrum : RealExteriorSwapSpectrumStatement n k δ J x d i j := by
  intro hδ hd hu hJ hij hi h
  have hdis (a : Fin 2) : (δ a).IsIrreducibleAdmissible ∧ ∃ z, IsDiscreteSeriesBlock realParameterSystem (δ a) z :=
    ⟨hδ a,realDiscreteParameter (d a),d a,hd a,hu a,rfl⟩
  have hs := realCenteredSegmentCharacter n k δ J x d hdis hd hJ
  have hs' := realSegmentSupportCharacter n k δ J x d hdis hd hJ swapBlocks
  have hp (f : Fin 2 → Multiset ℂ) : (∑ a, f a) = f i + f j := by
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact add_comm _ _
  rcases h with ⟨hj,both,m,h⟩ | ⟨hj,m,h⟩
  · refine realExteriorSwapData_of_support J x swapBlocks hs hs' ?_ h
    rw [realSegmentExponentSupport_sum k x d hu, hp, realSegmentBlockSpectrum_two (hd i) hi,
      realSegmentBlockSpectrum_two (hd j) hj, PairTranslation.parameter_spectrum]
  · refine realExteriorSwapData_of_support J x swapBlocks hs hs' ?_ h
    rw [realSegmentExponentSupport_sum k x d hu, hp, realSegmentBlockSpectrum_two (hd i) hi,
      realSegmentBlockSpectrum_one (hd j) hj, MixedTranslation.parameter_spectrum]

#check RealExteriorSwapSpectrumStatement
end Langlands.NormalizedIntertwining.Archimedean
