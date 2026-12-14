import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardPairedCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedProjection
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.Archimedean.RealLanglandsDominanceOrder

/-! # Infinitesimal character in every order of real segment induction -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.LocalFactor.Archimedean LeviTensor
open private exponentSupport_eq_ofFn from Langlands.Representation.Archimedean.RealLanglandsDominanceOrder
open private realizes_centered_segmentReversal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointIntervalImage
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The specified character for every enumeration of a fixed support list. -/
def RealInducedSupportCharacter {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
    (l : List ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (hσ : Function.Involutive σ) (lam : Fin N → ℂ),
    l.Perm (List.ofFn lam) → HasSpecifiedInfinitesimalCharacter (glReal N)
      (realInducedPairModule π s).lieAction (realPairedNormalizedCharacter σ hσ lam)

theorem realInducedSupportCharacter {N : ℕ} {B : BlockShape N} (π : Blocks ℝ B) (s : Fin B.length → ℂ)
    (d : Fin B.length → RealBlock) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hd : ∀ i, IsRealLanglandsParameter (π i) [d i]) :
    RealInducedSupportCharacter π s (realExponentSupport (realTwistedList d s)) := by
  intro σ hσ lam hl
  let ds := realTwistedList d s
  have hrank : ∀ i, (d i).rank = B.size i := fun i =>
    (RealCartanBlockLayout.realRank_singleton (d i)).symm.trans (hd i).1
  rw [exponentSupport_eq_ofFn ds (realRank_twistedList d s hrank)] at hl
  rw [← (realPairedNormalizedCharacter_eq_iff σ hσ _ _).mpr hl]
  obtain ⟨e,he⟩ := exists_realInducedEquiv π s d hπ hd ds rfl
  rw [mem_coefficientIntertwiners] at he
  exact HasSpecifiedInfinitesimalCharacter.of_surjective (glReal N) e.toLinearMap
    (fun Y v => he.2 (complexInclusion (glReal N) Y) v) e.surjective (realStandardPairedCharacter ds σ hσ)

variable {m : ℕ} (n k : Fin m → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
  (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin m → ℂ) (d : Fin m → RealBlock)

/-- Repeat each discrete parameter along its centered segment, twist by the position
parameter and expand each real block into one or two complex exponents. -/
def realSegmentExponentSupport {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℂ) (d : Fin m → RealBlock) : List ℂ :=
  realExponentSupport (realTwistedList (fun j => d ((segmentPosition k).symm j).1) (segmentParameter k x))

theorem realCenteredSegmentCharacter
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t)
    (hd : ∀ i, IsRealLanglandsParameter (δ i) [d i])
    (hJ : ∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) :
    RealInducedSupportCharacter J x (realSegmentExponentSupport k x d) := by
  obtain ⟨E,hE,_⟩ := realizes_centered_segmentReversal realDiscreteSeriesSegmentRealization 1 n k δ hδ J hJ x
  let B := segmentShape n k
  let w := segmentReversal k
  let D := fun j => d ((segmentPosition k).symm j).1
  let s := segmentParameter k x
  let P := permutedBlocks (B := B) w (segmentBlocks k δ)
  let t := permutedParameter (B := B) w s
  have hc := realInducedSupportCharacter P t (fun j => D (w⁻¹ j))
    (fun j => (hδ ((segmentPosition k).symm (w⁻¹ j)).1).1)
    (fun j => hd ((segmentPosition k).symm (w⁻¹ j)).1)
  have hperm : (realTwistedList (fun j => D (w⁻¹ j)) t).Perm (realTwistedList D s) :=
    (w⁻¹).ofFn_comp_perm (fun j => RealComplexTwist.realBlockComplexTwist (s j) (D j))
  intro σ hσ lam hl
  exact HasSpecifiedInfinitesimalCharacter.of_injective _ E.val
    ((realInducedPairModule_intertwines J x P t E.val).mpr E.property).2 hE
    (hc σ hσ lam ((hperm.flatMap_right realBlockSupport).trans hl))

private theorem support_transport {N M : ℕ} {B : BlockShape N} {C : BlockShape M}
    {π : Blocks ℝ B} {τ : Blocks ℝ C} {s : Fin B.length → ℂ} {t : Fin C.length → ℂ} {l l' : List ℂ}
    (hN : N = M) (hB : HEq B C) (hπ : HEq π τ) (hs : HEq s t) (hl : l.Perm l')
    (h : RealInducedSupportCharacter π s l) : RealInducedSupportCharacter τ t l' := by
  subst M
  obtain rfl := eq_of_heq hB
  cases hπ
  cases hs
  exact fun σ hσ lam h' => h σ hσ lam (hl.trans h')

private theorem ofFn_perm_equiv {a b : ℕ} (e : Fin a ≃ Fin b) (f : Fin a → RealBlock)
    (g : Fin b → RealBlock) (h : ∀ j, f j = g (e j)) : (List.ofFn f).Perm (List.ofFn g) := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst b
  rw [show f = g ∘ e from funext h]
  exact Equiv.Perm.ofFn_comp_perm e g

theorem realSegmentExponentSupport_perm (ρ : Equiv.Perm (Fin m)) :
    (realSegmentExponentSupport (fun i => k (ρ⁻¹ i)) (fun i => x (ρ⁻¹ i)) (fun i => d (ρ⁻¹ i))).Perm (realSegmentExponentSupport k x d) := by
  let k' := (fun i => k (ρ⁻¹ i))
  let e := (segmentPosition k').symm.trans
    ((Equiv.sigmaCongrLeft (β := fun i : Fin m => Fin (k i + 1)) ρ⁻¹).trans (segmentPosition k))
  apply List.Perm.flatMap_right
  apply ofFn_perm_equiv e
  intro j
  have hlabel : (segmentPosition k).symm (e j) = ⟨ρ⁻¹ ((segmentPosition k').symm j).1,
      ((segmentPosition k').symm j).2⟩ := by
    change (segmentPosition k).symm (segmentPosition k
      ((Equiv.sigmaCongrLeft (β := fun i : Fin m => Fin (k i + 1)) ρ⁻¹)
        ((segmentPosition k').symm j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  dsimp only
  unfold segmentParameter
  rw [hlabel]

/-- The same exponent support gives the character in every order of the segment blocks. -/
def RealSegmentSupportCharacterStatement : Prop :=
  (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
  (∀ i, IsRealLanglandsParameter (δ i) [d i]) →
  (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
  ∀ ρ : Equiv.Perm (Fin m), RealInducedSupportCharacter
    (permutedBlocks (B := segmentBlockShape n k) ρ J) (permutedParameter (B := segmentBlockShape n k) ρ x)
    (realSegmentExponentSupport k x d)

theorem realSegmentSupportCharacter : RealSegmentSupportCharacterStatement n k δ J x d := by
  intro hδ hd hJ ρ
  let J' : Blocks ℝ (segmentBlockShape (fun i => n (ρ⁻¹ i)) (fun i => k (ρ⁻¹ i))) := fun i => J (ρ⁻¹ i)
  have hc := realCenteredSegmentCharacter (fun i => n (ρ⁻¹ i)) (fun i => k (ρ⁻¹ i)) (fun i => δ (ρ⁻¹ i)) J' (fun i => x (ρ⁻¹ i))
    (fun i => d (ρ⁻¹ i)) (fun i => hδ (ρ⁻¹ i)) (fun i => hd (ρ⁻¹ i)) (fun i => hJ (ρ⁻¹ i))
  obtain ⟨hN,hB,hπ,hs⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := (fun i => x (ρ⁻¹ i))) (π' := permutedBlocks (B := segmentBlockShape n k) ρ J)
    (s' := permutedParameter (B := segmentBlockShape n k) ρ x)
    (Equiv.refl (Fin m)) (Equiv.refl (Fin m)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  exact support_transport hN hB hπ hs (realSegmentExponentSupport_perm k x d ρ) hc

theorem length_realSegmentExponentSupport (hd : ∀ i, IsRealLanglandsParameter (δ i) [d i]) :
    (realSegmentExponentSupport k x d).length = ∑ i, (k i + 1) * (n i + 1) := by
  unfold realSegmentExponentSupport
  rw [length_realExponentSupport]
  apply realRank_twistedList (B := segmentShape n k)
  intro j
  exact (RealCartanBlockLayout.realRank_singleton _).symm.trans (hd ((segmentPosition k).symm j).1).1

#check RealSegmentSupportCharacterStatement
end Langlands.NormalizedIntertwining.Archimedean
