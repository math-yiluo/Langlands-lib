import Langlands.HarmonicAnalysis.UnitConjugation.HoweFiniteness
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentGradingAverage
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessStatement
import Mathlib.Analysis.Normed.Ring.Units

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
private def HasDecreasingAverages (Γ : Subgroup Aˣ) (j : ℤ) (X : A) (a t : ℕ) : Prop :=
  ∀ h : ℕ, t ≤ h → ∀ lam ∈ orderLevel R ϖ a,
    ∃ f : SchwartzBruhat A, f ∈ latticeInvariantTests (orderLevel R ϖ j) ∧
      (∀ z, f z ≠ 0 → z ∈ orderLevel R ϖ (-(h : ℤ) + 1)) ∧
      ∀ T : Distribution A, IsSubgroupConjugationInvariant Γ T →
        T f = T (latticeCosetTest (orderLevel R ϖ j) (isOpen_orderLevel hR j)
          (isCompact_orderLevel hR hϖ j) (ϖ ^ (-(h : ℤ)) • (X + lam)))

omit [IsNonarchimedeanLocalField F] [CharZero F] [FiniteDimensional F A] in
private theorem hasDecreasingAverages_neg_of_zero {Γ : Subgroup Aˣ} {X : A} {a t : ℕ}
    (hAvg : HasDecreasingAverages hR hϖ Γ 0 X a t) (n : ℕ) :
    HasDecreasingAverages hR hϖ Γ (-(n : ℤ)) X a (t + n) := by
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
    have hT' : IsSubgroupConjugationInvariant Γ T' := by
      apply (isSubgroupConjugationInvariant_iff Γ _).mpr
      intro u hu g
      have hc : pullback e (pullback (conjugationHomeomorph u) g) =
          pullback (conjugationHomeomorph u) (pullback e g) := by
        apply Hecke.TestFunction.ext
        intro z
        simp only [pullback_apply, he, conjugationHomeomorph_apply, mul_smul_comm, smul_mul_assoc]
      change T (pullback e (pullback (conjugationHomeomorph u) g)) = T (pullback e g)
      rw [hc]
      exact (isSubgroupConjugationInvariant_iff Γ _).mp hT u hu _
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

omit [CharZero F] [FiniteDimensional F A] in
/-- An open finite-index subgroup contains both the units congruent to `1` at the
first order level and the images of the contracting scalar under monoid homomorphisms.
A sufficiently high power of a contracting scalar achieves both conditions. -/
theorem exists_subgroup_orderLevel_scalar [ProperSpace A] (hR : IsCompactOpenOrder F R)
    (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ)) (hIndex : Γ.FiniteIndex) :
    ∃ (ϖ : F) (hϖ : ϖ ≠ 0), valuation F ϖ < 1 ∧
      (∀ g : Aˣ, (g : A) - 1 ∈ orderLevel R ϖ 1 → g ∈ Γ) ∧
      (∀ f : F →* A, Units.map f (Units.mk0 ϖ hϖ) ∈ Γ) := by
  obtain ⟨q, hqv, hq1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation F)
  have hq : q ≠ 0 := by simpa using hqv
  let U := (fun x : A => x + 1) ⁻¹' (Units.val '' (Γ : Set Aˣ))
  have hU : U ∈ 𝓝 (0 : A) := by
    apply ((Units.isOpenMap_val _ hΓ).preimage (continuous_id.add continuous_const)).mem_nhds
    exact ⟨1, Γ.one_mem, by simp⟩
  obtain ⟨d, hd⟩ := exists_orderLevel_subset hR hq hq1 hU
  let k := (d + 1) * Γ.index.factorial
  have hk : 0 < k := Nat.mul_pos (Nat.succ_pos d) (Nat.factorial_pos _)
  have hdk : d ≤ k :=
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  refine ⟨q ^ k, pow_ne_zero _ hq, ?_, ?_, ?_⟩
  · rw [map_pow]
    exact pow_lt_one₀ zero_le hq1 hk.ne'
  · intro g hg
    have hgk : (g : A) - 1 ∈ orderLevel R q (k : ℤ) := by
      rw [mem_orderLevel, ← zpow_natCast, ← zpow_mul, mul_neg, mul_one] at hg
      exact hg
    have hdk' : (d : ℤ) ≤ k := by exact_mod_cast hdk
    have hgd := orderLevel_anti hq hR.smul_mem hq1 hdk' hgk
    obtain ⟨u, hu, hug⟩ := hd hgd
    have hEq : u = g := Units.ext (by simpa only [sub_add_cancel] using hug)
    exact hEq ▸ hu
  · intro f
    have hPower : Units.mk0 (q ^ k) (pow_ne_zero _ hq) = Units.mk0 q hq ^ k := Units.ext rfl
    rw [hPower, map_pow]
    exact Γ.pow_mem_of_index_ne_zero_of_dvd hIndex.index_ne_zero _ fun m hm hmle =>
      dvd_mul_of_dvd_right (Nat.dvd_factorial hm hmle) _

variable [IsSemisimpleRing A] [ProperSpace A]

set_option maxHeartbeats 4000000 in
/-- The order criterion for characteristic conic finiteness under an open finite-index subgroup. -/
theorem subgroupCharacteristicConicFinitenessFromOrder (R : Subring A)
    (hR : IsCompactOpenOrder F R)
    (hIdempotents : ∀ J : Submodule A A, ∃ e ∈ R, IsIdempotentElem e ∧ J = Submodule.span A {e})
    (Γ : Subgroup Aˣ) (hΓ : IsOpen (Γ : Set Aˣ)) (hIndex : Γ.FiniteIndex) :
    SubgroupCharacteristicConicFiniteness Γ F := by
  classical
  obtain ⟨ϖ, hϖ, hϖ1, hΓprincipal, hΓgrading⟩ := exists_subgroup_orderLevel_scalar hR Γ hΓ hIndex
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
  have hData : ∀ x : Nil, ∃ a t, HasDecreasingAverages hR hϖ Γ 0 x.val a t := by
    intro x
    obtain ⟨m, hm⟩ := x.property.2
    obtain ⟨e, heR, hSplit⟩ := exists_isKernelFlagSplitting R hIdempotents hm
    exact exists_subgroup_decreasing_average hR hϖ hϖ1 Γ hΓprincipal hΓgrading heR
      hSplit.idem hSplit.orth hSplit.sum_eq_one 0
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
  let J := subgroupVanishingOnLatticeCosets Γ M hMo hMc B
  have hJ (T : Distribution A) (hT : T ∈ J) :=
    (mem_subgroupVanishingOnLatticeCosets Γ M hMo hMc B T).mp hT
  refine finiteDimensional_restrictToLatticeTests_of_decreasing_averages M hMo hMc J B K height
    (isCompact_orderLevel hR hϖ _) (fun T hT => (hJ T hT).2) ?_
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
    simpa only [hxEq] using hgEq T (hJ T hT).1

theorem characteristicConicFinitenessFromOrder (R : Subring A) :
    CharacteristicConicFinitenessFromOrderStatement F R := by
  intro hR hIdempotents
  exact (subgroupCharacteristicConicFiniteness_top_iff F).mp
    (subgroupCharacteristicConicFinitenessFromOrder R hR hIdempotents ⊤
      (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance)

end Langlands.HarmonicAnalysis.UnitConjugation
