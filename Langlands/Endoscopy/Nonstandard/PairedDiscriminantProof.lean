import Langlands.Endoscopy.Nonstandard.NgoRealizationSteps
import Langlands.Ngo.Nonstandard.DenominatorProof
import Langlands.Ngo.Nonstandard.RootScalingProof
import Langlands.Ngo.Nonstandard.PairedUnitsProof

/-! # Paired toral points have the same discriminant factor: proof -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures

open Weighted Langlands.Ngo Langlands.Ngo.Nonstandard
open scoped ValuativeRel TensorProduct

attribute [local instance] LocalField.Laurent.valuativeRel

section Valuation

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

theorem addValuation_natCast_nonneg (n : ℕ) : 0 ≤ v n := by
  induction n with
  | zero => simp [AddValuation.map_zero]
  | succ n ih =>
    push_cast
    exact le_trans (le_min ih (by rw [AddValuation.map_one])) (AddValuation.map_add v _ _)

theorem addValuation_natCast_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ} (hn : ¬ p ∣ n) :
    v n = 0 := by
  have hne : (n : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact hn
  have hz : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hn
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ((n : K))⁻¹ = r := by
    refine ⟨((n : ZMod p)⁻¹).val, ?_⟩
    have h := map_inv₀ (ZMod.castHom (dvd_refl p) K) (n : ZMod p)
    rw [map_natCast] at h
    rw [ZMod.natCast_val, ← h, ZMod.castHom_apply]
  have h1 := addValuation_natCast_nonneg v n
  have h2 := addValuation_natCast_nonneg v r
  rw [← hr, AddValuation.map_inv] at h2
  have ht : v n ≠ ⊤ := (AddValuation.ne_top_iff v).mpr hne
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp ht
  rw [← hx] at h1 h2 ⊢
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h2
  have : x = 0 := le_antisymm (by exact_mod_cast neg_nonneg.mp (by exact_mod_cast h2))
    (by exact_mod_cast h1)
  rw [this]
  rfl

theorem addValuation_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddValuation.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]

end Valuation

theorem pairedDiscriminant : PairedDiscriminantStatement := by
  intro A B ψ Γ _ _ ρ M h₁ h₂ k _ _ hk X Y hXY hX
  have hp : (ringChar k).Prime := hk.1.1
  have : Fact (ringChar k).Prime := ⟨hp⟩
  have : CharP (LaurentSeries k) (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective (ringChar k)
  have : CharP (SeparableClosure (LaurentSeries k)) (ringChar k) :=
    charP_of_injective_algebraMap
      (algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))).injective (ringChar k)
  let v := LocalField.algebraicExtensionAddValuation (LaurentSeries k)
    (SeparableClosure (LaurentSeries k))
  let := Fintype.ofFinite A.I
  let := Fintype.ofFinite B.I
  suffices hv : v X.rootProduct = v Y.rootProduct by
    unfold toralDiscriminantFactor
    rw [show v = LocalField.algebraicExtensionAddValuation (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) from rfl] at hv
    rw [hv]
  rcases (pairedUnits ψ k k hk).2.2 with h2 | ⟨hA, hB⟩
  · have h2p : ¬ ringChar k ∣ 2 := by
      have h2' : (2 : k) ≠ 0 := h2.ne_zero
      rw [Ne, show (2 : k) = ((2 : ℕ) : k) by norm_num, CharP.cast_eq_zero_iff k (ringChar k)] at h2'
      exact h2'
    obtain ⟨σ, qs, hσ⟩ := rootScaling ψ
    obtain ⟨n₀, f, g, hn₀, hf, hg⟩ := denominator ψ (ringChar k) hk.1
    have h2n : ¬ ringChar k ∣ 2 * n₀ := fun h => (hp.dvd_mul.mp h).elim h2p hn₀
    have hroot : ∀ j, v (Y (B.datum.root j)) = v (X (A.datum.root (σ j))) := by
      intro j
      obtain ⟨⟨-, hpull⟩, hden, hnum⟩ := hσ j
      have hfβ := hf (B.datum.root j)
      have hd : (qs j).den ∣ 2 * n₀ := hden n₀ ⟨f (B.datum.root j), hfβ.symm⟩
      have hm : (qs j).num.natAbs ∣ 2 * n₀ := hnum n₀ ⟨g (A.datum.root (σ j)), (hg _).symm⟩
      have hint : ((qs j).den : ℤ) • f (B.datum.root j) =
          ((n₀ : ℤ) * (qs j).num) • A.datum.root (σ j) := by
        apply Module.Flat.tensorProduct_mk_injective ℤ A.X ℚ
        change ratMap A.X _ = ratMap A.X _
        rw [map_zsmul, map_zsmul, hfβ, hpull, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
        congr 1
        have hq := Rat.mul_den_eq_num (qs j)
        push_cast
        rw [← hq]
        ring
      have hXint := congrArg X hint
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at hXint
      have hYβ : Y (n₀ • B.datum.root j) = X (f (B.datum.root j)) := hXY _ _ (by
        rw [map_nsmul, map_nsmul, hfβ])
      rw [map_nsmul, nsmul_eq_mul] at hYβ
      have heq : (((qs j).den : SeparableClosure (LaurentSeries k)) * (n₀ : _)) *
          Y (B.datum.root j) = ((n₀ : _) * ((qs j).num : _)) * X (A.datum.root (σ j)) := by
        rw [mul_assoc, hYβ]
        push_cast at hXint
        rw [← hXint]
      have hval := congrArg v heq
      have hden0 : v ((qs j).den : SeparableClosure (LaurentSeries k)) = 0 :=
        addValuation_natCast_eq_zero v (ringChar k) (fun h => h2n (dvd_trans h hd))
      have hn0 : v (n₀ : SeparableClosure (LaurentSeries k)) = 0 :=
        addValuation_natCast_eq_zero v (ringChar k) hn₀
      have hnum0 : v ((qs j).num : SeparableClosure (LaurentSeries k)) = 0 := by
        rcases Int.natAbs_eq (qs j).num with h | h
        · rw [h, Int.cast_natCast]
          exact addValuation_natCast_eq_zero v (ringChar k) (fun h' => h2n (dvd_trans h' hm))
        · rw [h, Int.cast_neg, Int.cast_natCast, AddValuation.map_neg]
          exact addValuation_natCast_eq_zero v (ringChar k) (fun h' => h2n (dvd_trans h' hm))
      rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul,
        hden0, hn0, hnum0] at hval
      simpa using hval
    unfold ToralPoint.rootProduct
    simp only
    rw [addValuation_prod, addValuation_prod, ← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl (fun j _ => (hroot j).symm)
  · unfold ToralPoint.rootProduct
    simp only [Fintype.prod_empty]

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
