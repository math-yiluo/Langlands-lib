import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorStep
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorIsolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentFusionProjection

/-! # The centered character for an exterior step -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear
open Langlands.LocalFactor.Archimedean Langlands.Classification.SegmentProductCuspidalEmbedding
open HighestStep UniversalEnvelopingAlgebra RealComplexTwist
open private support_ofFn block_spectrum from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentComplexStrings
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Interleave the two centered strings, starting at their lower endpoints. -/
def centeredPairParameter (N k : ℕ) (d : ComplexCharacterData) : Fin N → ℂ :=
  interleaved N (d.exponent - k/2 + d.weight/2) (d.exponent - k/2 - d.weight/2)

/-- Outer exponent of a discrete entry of a centered segment in descending order. -/
def descendingShift (k : ℕ) (i : Fin (k+1)) : ℂ := ((-(k : ℝ)/2 + k - i.val : ℝ) : ℂ)

theorem centeredPairParameter_zero (d : ComplexCharacterData) :
    centeredPairParameter 2 0 d = Singleton.discretePair d := by
  ext i
  fin_cases i <;> simp [centeredPairParameter,interleaved,Singleton.discretePair]

theorem centeredPairParameter_strings {N k : ℕ} (hn : (k+1)*2 = N) (d : ComplexCharacterData) :
    (List.ofFn (centeredPairParameter N k d) : Multiset ℂ) =
      realSegmentComplexString (k+1) (d.exponent + k/2 + d.weight/2) +
      realSegmentComplexString (k+1) (d.exponent + k/2 - d.weight/2) := by
  subst N
  rw [ofFn_multiset_eq_sum,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,
    ← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k+1))),realSegmentComplexString,
    realSegmentComplexString,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have hj : (j.rev.val : ℂ) + j.val = k := by
    exact_mod_cast (show j.rev.val + j.val = k by rw [Fin.val_rev]; omega)
  change ({(if (0 + 2*j.rev.val) % 2 = 0 then _ else _) +
    (((0 + 2*j.rev.val) / 2 : ℕ) : ℂ)} : Multiset ℂ) +
    {(if (1 + 2*j.rev.val) % 2 = 0 then _ else _) + (((1 + 2*j.rev.val) / 2 : ℕ) : ℂ)} = _
  rw [ite_eq_left (by omega),ite_eq_right (by omega),show (0 + 2*j.rev.val) / 2 = j.rev.val by omega,
    show (1 + 2*j.rev.val) / 2 = j.rev.val by omega]
  congr 2 <;> linear_combination hj

/-- The fine induction in every order has the centered character. The same
character occurs on the translated raised quotient. -/
def RealDualExteriorParameters : Prop :=
  ∀ {N k : ℕ} (hn : (k+1)*2 = N) (d : ComplexCharacterData) (δ : Block ℝ 2),
    δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
    IsRealUnitaryDiscreteBlock (.induced d) →
    let B := repeatedShape k 2 (by decide) hn
    let π : Blocks ℝ B := fun _ => δ
    let χ := dualExteriorCharacter (centeredPairParameter N k d)
    (∀ ρ : Equiv.Perm (Fin (k+1)), HasSpecifiedInfinitesimalCharacter (glReal N)
      (realInducedPairModule (permutedBlocks ρ π) (permutedParameter ρ (descendingShift k))).lieAction χ) ∧
    ∀ (δ' : Block ℝ 2) (X : Block ℝ N), δ'.IsIrreducibleAdmissible →
      IsRealLanglandsParameter δ' [.induced (nextData d)] →
      IsSegmentQuotient X δ' k (by decide) hn (-(k : ℝ)/2) →
      ∀ z : (glReal N).envelopingCenter, χ z = 1 →
        ∃ x, lift ℂ (dualExteriorTensor X (k+1) (1/2)).lieAction z.val x ≠ 0

#check RealDualExteriorParameters

theorem realDualExteriorParameters : RealDualExteriorParameters := by
  intro N k hn d δ hδ hp hu B π χ
  constructor
  · intro ρ
    apply realInducedSupportCharacter _ _ (fun _ => .induced d) (fun _ => hδ) (fun _ => hp)
    let l := fun i => realBlockComplexTwist (descendingShift k i) (.induced d)
    apply ((ρ⁻¹.ofFn_comp_perm l).flatMap_right realBlockSupport).trans
    rw [← Multiset.coe_eq_coe,centeredPairParameter_strings hn]
    change (realExponentSupport (List.ofFn l) : Multiset ℂ) = _
    rw [support_ofFn]
    have hs (i : Fin (k+1)) : descendingShift k i =
        (((k : ℝ)/2 - (i.val : ℝ) : ℝ) : ℂ) + 0 := by
      unfold descendingShift
      rw [add_zero]
      congr 1
      ring
    unfold l
    simp_rw [hs]
    rw [block_spectrum k 0 (.induced d) hu]
    simp [realSegmentBlockSpectrum,realSegmentComplexHead]
  · intro δ' X hδ' hp' hX z hz
    have hw : 0 < (nextData d).weight := by
      have : 0 < d.weight := hu.2
      change 0 < d.weight + 1
      omega
    have hds : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ' t :=
      ⟨_,RealBlock.induced (nextData d),hp',⟨hu.1,hw⟩,rfl⟩
    apply realSegmentQuotientWedge N k δ' (nextData d) X (-(k : ℝ)/2) hn hδ' hds hp' hw hX
      (1/2) _ (realShiftedWedgeModule N (k+1) (1/2)).2 (Equiv.refl _) (fun _ => rfl) z
    have he : interleaved N ((nextData d).exponent + ((-(k : ℝ)/2 : ℝ) : ℂ) +
        (nextData d).weight/2 - 1 + 1/2) ((nextData d).exponent + ((-(k : ℝ)/2 : ℝ) : ℂ) -
        (nextData d).weight/2 + 1/2) = centeredPairParameter N k d := by
      unfold centeredPairParameter
      congr 1 <;> simp [nextData] <;> ring
    rw [he]
    exact hz

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
