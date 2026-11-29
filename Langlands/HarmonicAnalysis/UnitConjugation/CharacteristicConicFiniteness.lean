import Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicHoweRestriction
import Langlands.HarmonicAnalysis.UnitConjugation.HoweFiniteness
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentGradingAverage

/-! # Howe finiteness for characteristic conic vanishing -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set Function Metric _root_.Topology ValuativeRel
open Hecke.TestFunction (pullback pullback_apply)

variable {F A : Type*} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [CharZero F] [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsModuleTopology F A]
  {R : Subring A} (hR : IsCompactOpenOrder F R) {ϖ : F} (hϖ : ϖ ≠ 0)
  (hϖ1 : valuation F ϖ < 1)

omit [CharZero F] [FiniteDimensional F A] in
include hϖ hϖ1 hR in
private theorem compact_subset_orderLevel_neg {K : Set A} (hK : IsCompact K) :
    ∃ N : ℕ, K ⊆ orderLevel R ϖ (-(N : ℤ)) := by
  let U (i : ℕ) : Set A := orderLevel R ϖ (-(i : ℤ))
  have hU : K ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (exists_mem_orderLevel_neg hR hϖ1 x)
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover U (fun i => isOpen_orderLevel hR _) hU
  refine ⟨I.sup id, fun x hx => ?_⟩
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hI hx)
  have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
  exact orderLevel_anti hϖ hR.smul_mem hϖ1 (by omega) hix

omit [CharZero F] [FiniteDimensional F A] in
private def HasDecreasingAverages (j : ℤ) (X : A) (a t : ℕ) : Prop :=
  ∀ h : ℕ, t ≤ h → ∀ lam ∈ orderLevel R ϖ a,
    ∃ f : SchwartzBruhat A, f ∈ latticeInvariantTests (orderLevel R ϖ j) ∧
      (∀ z, f z ≠ 0 → z ∈ orderLevel R ϖ (-(h : ℤ) + 1)) ∧
      ∀ T : Distribution A, IsConjugationInvariant T →
        T f = T (latticeCosetTest (orderLevel R ϖ j) (isOpen_orderLevel hR j)
          (isCompact_orderLevel hR hϖ j) (ϖ ^ (-(h : ℤ)) • (X + lam)))

omit [IsNonarchimedeanLocalField F] [CharZero F] [FiniteDimensional F A] in
private theorem hasDecreasingAverages_neg_of_zero {X : A} {a t : ℕ}
    (hAvg : HasDecreasingAverages hR hϖ 0 X a t) (n : ℕ) :
    HasDecreasingAverages hR hϖ (-(n : ℤ)) X a (t + n) := by
  classical
  intro h hh lam hlam
  let k := h - n
  have hk : (k : ℤ) = h - n := Nat.cast_sub (by omega)
  obtain ⟨f, hf, hSupp, hEq⟩ := hAvg k (by dsimp [k]; omega) lam hlam
  let c := ϖ ^ (n : ℤ)
  let e : A ≃ₜ A := Homeomorph.smul (Units.mk0 c (zpow_ne_zero _ hϖ))
  have he (z : A) : e z = c • z := rfl
  have hLevel (z : A) : e z ∈ orderLevel R ϖ 0 ↔ z ∈ orderLevel R ϖ (-(n : ℤ)) := by
    simpa only [he, c, neg_add_cancel] using zpow_smul_mem_orderLevel_iff hϖ (n : ℤ) (-(n : ℤ)) z
  refine ⟨pullback e f, ?_, ?_, fun T hT => ?_⟩
  · intro u hu z
    change f (e (z + u)) = f (e z)
    simp only [he, smul_add]
    exact hf (c • u) ((hLevel u).mpr hu) (c • z)
  · intro z hz
    have hzLevel := hSupp (e z) hz
    have hLevelEq : -(k : ℤ) + 1 = (-(h : ℤ) + 1) + n := by omega
    rw [hLevelEq] at hzLevel
    exact (zpow_smul_mem_orderLevel_iff hϖ (n : ℤ) (-(h : ℤ) + 1) z).mp hzLevel
  · let T' := Distribution.pushforward e T
    have hT' : IsConjugationInvariant T' := by
      apply (isConjugationInvariant_iff _).mpr
      intro u g
      have hc : pullback e (pullback (conjugationHomeomorph u) g) =
          pullback (conjugationHomeomorph u) (pullback e g) := by
        apply Hecke.TestFunction.ext
        intro z
        simp only [pullback_apply, he, conjugationHomeomorph_apply, mul_smul_comm, smul_mul_assoc]
      change T (pullback e (pullback (conjugationHomeomorph u) g)) = T (pullback e g)
      rw [hc]
      exact (isConjugationInvariant_iff _).mp hT u _
    let x := ϖ ^ (-(h : ℤ)) • (X + lam)
    have hx : e x = ϖ ^ (-(k : ℤ)) • (X + lam) := by
      rw [he, show c = ϖ ^ (n : ℤ) from rfl, show x = _ from rfl, smul_smul, ← zpow_add₀ hϖ]
      congr 2
      omega
    have hTest : pullback e (latticeCosetTest (orderLevel R ϖ 0) (isOpen_orderLevel hR 0)
        (isCompact_orderLevel hR hϖ 0) (e x)) =
        latticeCosetTest (orderLevel R ϖ (-(n : ℤ))) (isOpen_orderLevel hR _) (isCompact_orderLevel hR hϖ _) x := by
      apply Hecke.TestFunction.ext
      intro z
      rw [pullback_apply, latticeCosetTest_apply_eq, latticeCosetTest_apply_eq]
      have hz : e z - e x ∈ orderLevel R ϖ 0 ↔ z - x ∈ orderLevel R ϖ (-(n : ℤ)) := by
        simpa only [he, smul_sub] using hLevel (z - x)
      simp only [hz]
    have h := hEq T' hT'
    rw [← hx] at h
    simp only [T', Distribution.pushforward_apply, hTest] at h
    exact h

/-- In a finite-dimensional semisimple local algebra, a compact open order with
idempotent generators of all left ideals gives characteristic conic finiteness.
The cone is independent of the frequency lattice. -/
def CharacteristicConicFinitenessFromOrderStatement (F : Type*) [NontriviallyNormedField F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] [NormedAlgebra F A]
    [FiniteDimensional F A] [IsSemisimpleRing A] [ProperSpace A] [IsModuleTopology F A]
    (R : Subring A) : Prop :=
  IsCompactOpenOrder F R →
    (∀ J : Submodule A A, ∃ e ∈ R, IsIdempotentElem e ∧ J = Submodule.span A {e}) →
    CharacteristicConicFiniteness (A := A) F

variable [IsSemisimpleRing A] [ProperSpace A]

set_option maxHeartbeats 4000000 in
theorem characteristicConicFinitenessFromOrder (R : Subring A) :
    CharacteristicConicFinitenessFromOrderStatement F R := by
  classical
  intro hR hIdempotents
  obtain ⟨ϖ, hϖv, hϖ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation F)
  have hϖ : ϖ ≠ 0 := by simpa using hϖv
  let S : Set A := (R : Set A) ∩ (orderLevel R ϖ 1 : Set A)ᶜ
  have hS : IsCompact S := hR.isCompact.inter_right (isOpen_orderLevel hR 1).isClosed_compl
  let Nil : Set A := S ∩ {x | IsNilpotent x}
  have hNilClosed : IsClosed {x : A | IsNilpotent x} := by
    have hEq : {x : A | IsNilpotent x} = characteristicSize F ⁻¹' {0} := by
      ext x
      exact (characteristicSize_eq_zero_iff x).symm
    rw [hEq]
    exact isClosed_singleton.preimage continuous_characteristicSize
  have hNil : IsCompact Nil := hS.inter_right hNilClosed
  have hData : ∀ x : Nil, ∃ a t, HasDecreasingAverages hR hϖ 0 x.val a t := by
    intro x
    obtain ⟨m, hm⟩ := x.property.2
    obtain ⟨e, heR, hSplit⟩ := exists_isKernelFlagSplitting R hIdempotents hm
    exact exists_decreasing_average hR hϖ hϖ1 heR hSplit.idem hSplit.orth hSplit.sum_eq_one 0
      x.property.1.1 (fun i j hij => hSplit.mul_mul_eq_zero_self hij)
      (fun w hw => hSplit.exists_commutator_eq (F := F) hw)
  choose a t hAverages using hData
  let U : Nil → Set A := fun x => {y | y - x.val ∈ orderLevel R ϖ (a x)}
  have hUo : ∀ x, IsOpen (U x) := fun x => (isOpen_orderLevel hR _).preimage (continuous_id.sub continuous_const)
  obtain ⟨I, hI⟩ := hNil.elim_finite_subcover U hUo (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, by simp [U, (orderLevel R ϖ _).zero_mem]⟩)
  let V : Set A := ⋃ x ∈ I, U x
  have hV : IsOpen V := isOpen_biUnion fun x _ => hUo x
  obtain ⟨δ, hδ, hCone⟩ := exists_characteristicCone_inter_subset (F := F) hS hV (fun x hx hnil => hI ⟨hx, hnil⟩)
  refine ⟨δ, hδ, fun L _ hLc => ?_⟩
  obtain ⟨n, hn⟩ := compact_subset_orderLevel_neg hR hϖ hϖ1 hLc
  let M := orderLevel R ϖ (-(n : ℤ))
  let hMo := isOpen_orderLevel hR (ϖ := ϖ) (-(n : ℤ))
  let hMc := isCompact_orderLevel hR hϖ (-(n : ℤ))
  refine ⟨M, hMo, hMc, hn, fun b _ => ?_⟩
  obtain ⟨N, hN⟩ := compact_subset_orderLevel_neg hR hϖ hϖ1 (isCompact_closedBall (0 : A) b)
  let N₀ := max N (I.sup t + n)
  let K : Set A := orderLevel R ϖ (-(N₀ : ℤ))
  let B := {x : A | b < ‖x‖ ∧ x ∉ characteristicCone F δ}
  let height : A → ℕ := fun x => Nat.find (exists_mem_orderLevel_neg hR hϖ1 x)
  have hHeight (x : A) : x ∈ orderLevel R ϖ (-(height x : ℤ)) :=
    Nat.find_spec (exists_mem_orderLevel_neg hR hϖ1 x)
  have hHeightLe (x : A) (p : ℕ) (hx : x ∈ orderLevel R ϖ (-(p : ℤ))) : height x ≤ p := Nat.find_le hx
  apply howeFinitenessFromAverages M hMo hMc B K height (isCompact_orderLevel hR hϖ _)
  intro x hxB hxK
  let h := height x
  have hh : N₀ < h := by
    by_contra! hle
    exact hxK (orderLevel_anti hϖ hR.smul_mem hϖ1 (by omega) (hHeight x))
  have hOne : 1 ≤ h := Nat.succ_le_of_lt ((Nat.zero_le N₀).trans_lt hh)
  have hLevel : -((h - 1 : ℕ) : ℤ) = -(h : ℤ) + 1 := by
    rw [Nat.cast_sub hOne, Nat.cast_one]
    ring
  have hxLarge : b < ‖x‖ := by
    by_contra! hle
    exact hxK (orderLevel_anti hϖ hR.smul_mem hϖ1 (by
      have hNle : N ≤ N₀ := le_max_left _ _
      omega) (hN (by simpa only [mem_closedBall, dist_zero_right] using hle)))
  have hxCone : x ∈ characteristicCone F δ := by
    by_contra hNot
    exact hxB ⟨hxLarge, hNot⟩
  let X := ϖ ^ (h : ℤ) • x
  have hXS : X ∈ S := by
    refine ⟨?_, ?_⟩
    · apply (mem_orderLevel_zero (ϖ := ϖ)).mp
      simpa only [neg_add_cancel] using (zpow_smul_mem_orderLevel_iff hϖ (h : ℤ) (-(h : ℤ)) x).mpr (hHeight x)
    · intro hX
      have hX' : X ∈ orderLevel R ϖ ((-(h : ℤ) + 1) + h) := by rwa [show (-(h : ℤ) + 1) + h = 1 by ring]
      have hx' := (zpow_smul_mem_orderLevel_iff hϖ (h : ℤ) (-(h : ℤ) + 1) x).mp hX'
      rw [← hLevel] at hx'
      have := hHeightLe x (h - 1) hx'
      omega
  have hXcone : X ∈ characteristicCone F δ :=
    (smul_mem_characteristicCone_iff δ (zpow_ne_zero (h : ℤ) hϖ) x).mpr hxCone
  obtain ⟨i, hi, hXi⟩ := mem_iUnion₂.mp (hCone ⟨hXS, hXcone⟩)
  have ht : t i + n ≤ h := by
    have hiLe : t i ≤ I.sup t := Finset.le_sup hi
    have hSupLe : I.sup t + n ≤ N₀ := le_max_right _ _
    omega
  have hPerturb : X - i.val ∈ orderLevel R ϖ (a i) := hXi
  obtain ⟨g, hg, hgSupp, hgEq⟩ := hasDecreasingAverages_neg_of_zero hR hϖ (hAverages i) n h ht _ hPerturb
  refine ⟨⟨g, hg⟩, fun z hz => ?_, fun T hT => ?_⟩
  · have hZ := hgSupp z hz
    rw [← hLevel] at hZ
    exact (hHeightLe z (h - 1) hZ).trans_lt (Nat.sub_lt (by omega) (by decide))
  · have hxEq : ϖ ^ (-(h : ℤ)) • (i.val + (X - i.val)) = x := by
      rw [add_sub_cancel, show X = _ from rfl, smul_smul, ← zpow_add₀ hϖ, neg_add_cancel, zpow_zero, one_smul]
    simpa only [hxEq] using hgEq T hT

end Langlands.HarmonicAnalysis.UnitConjugation
