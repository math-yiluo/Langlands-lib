import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorSwapSpectrum
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationEndpoints

/-! # Ordering the discrete parameters before exterior translation -/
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
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The nonzero discrete parameters come exactly from rank two. -/
theorem realDiscreteParameter_rank {n : ℕ} {δ : Block ℝ (n + 1)} {d : RealBlock}
    (hd : IsRealLanglandsParameter δ [d]) (hu : IsRealUnitaryDiscreteBlock d) :
    (n = 0 ∧ realDiscreteParameter d = 0) ∨ (n = 1 ∧ 0 < realDiscreteParameter d) := by
  have hr := (RealCartanBlockLayout.realRank_singleton d).symm.trans hd.1
  cases d with
  | character c =>
    change 1 = n + 1 at hr
    exact Or.inl ⟨by omega,rfl⟩
  | induced c =>
    change 2 = n + 1 at hr
    have hw : (0 : ℝ) < c.weight := by exact_mod_cast (show 0 < c.weight from hu.2)
    exact Or.inr ⟨by omega,half_pos hw⟩

variable (n k : Fin 2 → ℕ) (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ)
  (d : Fin 2 → RealBlock) (i j : Fin 2)
local notation "b" => realSegmentComplexHead (k i) (x i) (d i)
local notation "b'" => realSegmentComplexHead (k j) (x j) (d j)
local notation "t" => realDiscreteParameter (d i)
local notation "u" => realDiscreteParameter (d j)
local notation "Shift" => RealExteriorShiftAt (B := segmentBlockShape n k) J x swapBlocks

/-- Increase just the discrete parameter at `i`. -/
def realRaisedParameter (d : Fin 2 → RealBlock) (i : Fin 2) (m : ℕ) (a : Fin 2) : ℝ :=
  realDiscreteParameter (d a) + if a = i then m else 0

/-- Large one-sided shift with the other segment unchanged. -/
def RealOneSidedShift {M : ℕ} (lam : ℕ → Fin M → ℂ) : Prop :=
  ∃ (m : ℕ) (δ' : ∀ a, Block ℝ (n a + 1)) (π : Blocks ℝ (segmentBlockShape n k)),
    k 0 ≤ m ∧ (∀ a, (δ' a).IsIrreducibleAdmissible ∧
      IsDiscreteSeriesBlock realParameterSystem (δ' a) (realRaisedParameter d i m a)) ∧
    (∀ a, IsSegmentQuotient (π a) (δ' a) (k a) (n a).succ_pos rfl (-(k a : ℝ) / 2)) ∧
    RealBlockExteriorShift (k i + 1) m (π i) (J i) ∧ π j = J j ∧
    RealExteriorProjectionAt (k i + 1) m (lam m) (realInducedPairModule π x)

private theorem pair_sum {A : Type} [AddCommMonoid A] (hij : i ≠ j) (f : Fin 2 → A) :
    (∑ a, f a) = f i + f j := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact add_comm _ _

private theorem pair_cases (hij : i ≠ j) (a : Fin 2) : a = i ∨ a = j := by omega

theorem realOneSidedShift_swap {M : ℕ} {lam : ℕ → Fin M → ℂ} (hij : i ≠ j) (hut : u ≤ t)
    (hk : k 1 = 0) (hg : upperEndpoint k x 1 - upperEndpoint k x 0 = 0 ∨
      upperEndpoint k x 1 - upperEndpoint k x 0 = 1 / 2)
    (h : RealOneSidedShift n k J x d i j lam) : ∃ m : ℕ, Shift (k i+1) m (lam m) := by
  obtain ⟨m,δ',π,hm,hδ',hπ,hshift,hfix,hproj⟩ := h
  let z := realRaisedParameter d i m
  have hz : (m : ℝ) ≤ |z 0 - z 1| := by
    have ha : |z 0 - z 1| = |z i - z j| := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact abs_sub_comm _ _
    rw [ha]
    apply le_trans _ (le_abs_self _)
    simp [z, realRaisedParameter, hij.symm]
    linarith
  have hw : RealCenteredPairWeightedBound k x z := by
    have hm' : (k 0 : ℝ) ≤ m := by exact_mod_cast hm
    apply realCenteredPairWeightedBound_of_upper hk
    · rcases hg with h | h <;> linarith
    · rcases hg with h | h <;> linarith
  obtain ⟨f,hf⟩ := realCenteredPairWeightedSwap n k δ' π x z hδ' hπ hw
  let q := fun a : Fin 2 => if a = i then k i + 1 else 0
  refine ⟨m,π,q,?_,?_,⟨f,hf.1⟩,hproj⟩
  · refine (pair_sum i j hij q).trans ?_
    simp [q,hij.symm]
  · intro a
    rcases pair_cases i j hij a with rfl | rfl
    · simpa [q] using hshift
    · exact Or.inl ⟨ite_eq_right hij.symm,hfix⟩

/-- The three alternatives after ordering by decreasing discrete parameter. -/
def RealOrderedShiftCases : Prop :=
  (n j = 0 → RealOneSidedShift n k J x d i j
    (fun m => MixedTranslation.parameter (k i).succ_pos (k j).succ_pos m b b' t)) ∧
  (n j = 1 → u < t → RealOneSidedShift n k J x d i j
    (fun m => PairTranslation.parameter (k i).succ_pos (k j).succ_pos false m b b' t u)) ∧
  (n j = 1 → u = t → ∃ m : ℕ, Shift (k i+1+(k j+1)) m
    (PairTranslation.parameter (k i).succ_pos (k j).succ_pos true m b b' t u))

/-- Realization conditions for the remaining upper lattice band, ordered by
parameter with explicit inequalities on the complex endpoints. -/
def RealUpperOrderedShifts : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ a, Block ℝ (n a + 1)) (J : Blocks ℝ (segmentBlockShape n k))
    (x : Fin 2 → ℂ) (d : Fin 2 → RealBlock),
    (∀ a, (δ a).IsIrreducibleAdmissible) →
    (∀ a, IsRealLanglandsParameter (δ a) [d a]) → (∀ a, IsRealUnitaryDiscreteBlock (d a)) →
    (∀ a, IsSegmentQuotient (J a) (δ a) (k a) (n a).succ_pos rfl (-(k a : ℝ) / 2)) →
    0 < k 0 → k 1 = 0 → ¬ RealCenteredPairOffLattice k x (realDiscreteParameter ∘ d) →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) →
    1 + |realDiscreteParameter (d 0) - realDiscreteParameter (d 1)| ≤ (k 0 : ℝ) + g →
    ∀ i j : Fin 2, i ≠ j → n i = 1 → 0 < realDiscreteParameter (d i) →
      0 ≤ realDiscreteParameter (d j) → realDiscreteParameter (d j) ≤ realDiscreteParameter (d i) →
      |(realSegmentComplexHead (k i) (x i) (d i)).re - (realSegmentComplexHead (k j) (x j) (d j)).re| ≤
        realDiscreteParameter (d i) - realDiscreteParameter (d j) → RealOrderedShiftCases n k J x d i j

/-- Reduction of both point conclusions to the ordered shifts. -/
def RealOrderedShiftReductionStatement : Prop :=
  RealUpperOrderedShifts → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realOrderedShiftReduction : RealOrderedShiftReductionStatement := by
  intro h
  apply realExteriorPointReduction
  intro n k δ J x z hδ hJ htwo hk₀ hk₁ hlat g hgap hwide
  choose d hd hu hz using fun a => (hδ a).2
  have he : z = realDiscreteParameter ∘ d := funext fun a => (hz a).symm
  subst z
  have hr a := realDiscreteParameter_rank (hd a) (hu a)
  have hnonneg (a) : 0 ≤ realDiscreteParameter (d a) := by
    rcases hr a with h | h
    · exact h.2.ge
    · exact h.2.le
  have hbound := realLatticeUpperEndpointsBound n k δ x (realDiscreteParameter ∘ d)
    (fun a => (hδ a).2) hlat hgap
  obtain ⟨i,j,hij,hut⟩ : ∃ i j : Fin 2, i ≠ j ∧ realDiscreteParameter (d j) ≤ realDiscreteParameter (d i) := by
    rcases le_total (realDiscreteParameter (d 0)) (realDiscreteParameter (d 1)) with e | e
    · exact ⟨1,0,by decide,e⟩
    · exact ⟨0,1,by decide,e⟩
  have hi : n i = 1 ∧ 0 < realDiscreteParameter (d i) := by
    obtain ⟨a,ha⟩ := htwo
    have hpos := ((hr a).resolve_left (fun h => by omega)).2
    have hp : 0 < realDiscreteParameter (d i) := by
      rcases pair_cases i j hij a with rfl | rfl
      · exact hpos
      · exact lt_of_lt_of_le hpos hut
    exact (hr i).resolve_left fun h => hp.ne' h.2
  have hb : |(realSegmentComplexHead (k i) (x i) (d i)).re - (realSegmentComplexHead (k j) (x j) (d j)).re| ≤ realDiscreteParameter (d i) - realDiscreteParameter (d j) := by
    rw [realSegmentComplexHead_re _ _ _ (hu i),realSegmentComplexHead_re _ _ _ (hu j)]
    change |upperEndpoint k x i - upperEndpoint k x j| ≤ _
    rw [← abs_of_nonneg (sub_nonneg.mpr hut)]
    have hp : ∀ f : Fin 2 → ℝ, |f i - f j| = |f 0 - f 1| := by
      intro f
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl | exact abs_sub_comm _ _
    rw [hp (upperEndpoint k x), abs_sub_comm]
    change _ ≤ |(realDiscreteParameter ∘ d) i - (realDiscreteParameter ∘ d) j|
    rw [hp (realDiscreteParameter ∘ d), abs_of_nonneg (show 0 ≤ upperEndpoint k x 1 - upperEndpoint k x 0 by
      change 0 ≤ g; rcases hgap with e | e <;> linarith)]
    exact hbound
  obtain ⟨hm,hp,heq⟩ := h n k δ J x d (fun a => (hδ a).1) hd hu hJ hk₀ hk₁ hlat hgap hwide
    i j hij hi.1 hi.2 (hnonneg j) hut hb
  apply realExteriorSwapSpectrum n k δ J x d i j (fun a => (hδ a).1) hd hu hJ hij hi.1
  rcases hr j with hj | hj
  · exact Or.inr ⟨hj.1,realOneSidedShift_swap n k J x d i j hij hut hk₁ hgap (hm hj.1)⟩
  · left
    refine ⟨hj.1,?_⟩
    rcases hut.eq_or_lt with e | e
    · exact ⟨true,heq hj.1 e⟩
    · exact ⟨false,realOneSidedShift_swap n k J x d i j hij hut hk₁ hgap (hp hj.1 e)⟩

#check RealOrderedShiftReductionStatement
end Langlands.NormalizedIntertwining.Archimedean
