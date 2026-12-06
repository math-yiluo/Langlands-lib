import Langlands.Algebra.CentralLieProjection
import Langlands.Algebra.LieWeightCenterProjection
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight
import Langlands.Representation.Archimedean.UpperVermaCharacter
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal

/-! # Uniqueness of the compact-place matrix Lie type -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.SpecialLinearWeights
open Langlands.Automorphic.ComplexPlaceParameter
open LieAlgebra.SpecialLinear (sl)
open scoped BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "A" => Matrix (Fin n) (Fin n) ℂ
local notation "Eij" => fun (i j : Fin n) => Matrix.single i j (1 : ℂ)

private theorem wsum_re_antitone (p : Fin n → ℕ) :
    Antitone (fun i : Fin n => (wsum p i).re) := by
  intro i j hij
  simp only [wsum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro k _
  by_cases hj : j.val ≤ k.val
  · simp [hj, hij.trans hj]
  · by_cases hi : i.val ≤ k.val
    · simp [hi, hj]
    · simp [hi, hj]

private theorem exists_matrix_highestWeight {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (hn : 0 < n)
    (ξ : A →ₗ⁅ℂ⁆ Module.End ℂ V) (c : ℂ) (hc : ξ 1 = c • 1) :
    ∃ (v : V) (μ : Fin n → ℂ), v ≠ 0 ∧
      (∀ i j, i < j → ξ (Eij i j) v = 0) ∧ (∀ i, ξ (Eij i i) v = μ i • v) ∧
      Antitone (fun i => (μ i).re) := by
  let σ := ξ.comp (sl (Fin n) ℂ).incl
  obtain ⟨v, hv, hu, p, hp⟩ := SpecialLinearWeights.exists_highestWeight σ
  let i₀ : Fin n := ⟨0, hn⟩
  let δ : Fin n → ℂ := fun i => wsum p i - wsum p i₀
  let κ : ℂ := (n : ℂ)⁻¹ * (c - ∑ i, δ i)
  let μ : Fin n → ℂ := fun i => δ i + κ
  have hdiff (i : Fin n) : ξ (Eij i i) v - ξ (Eij i₀ i₀) v = δ i • v := by
    have h := hp i
    change ξ ((Ed i : sl (Fin n) ℂ) : A) v = (wsum p i - wsum p (zeroIdx i)) • v at h
    rw [val_Ed, map_sub, LinearMap.sub_apply] at h
    exact h
  have hsum : ∑ i : Fin n, ξ (Eij i i) v = c • v := by
    rw [← LinearMap.sum_apply, ← map_sum, Matrix.sum_single_eq_diagonal, Matrix.diagonal_one, hc,
      LinearMap.smul_apply, Module.End.one_apply]
  have hsum_diff : c • v - (n : ℂ) • ξ (Eij i₀ i₀) v = (∑ i, δ i) • v := by
    calc
      _ = ∑ i : Fin n, (ξ (Eij i i) v - ξ (Eij i₀ i₀) v) := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_smul_eq_nsmul]
      _ = _ := by simp only [hdiff, Finset.sum_smul]
  have hscale : (n : ℂ) • ξ (Eij i₀ i₀) v = (c - ∑ i, δ i) • v := by
    calc
      _ = c • v - (c • v - (n : ℂ) • ξ (Eij i₀ i₀) v) := by abel
      _ = _ := by rw [hsum_diff, sub_smul]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hzero : ξ (Eij i₀ i₀) v = κ • v := by
    calc
      _ = (n : ℂ)⁻¹ • ((n : ℂ) • ξ (Eij i₀ i₀) v) := by
        rw [smul_smul, inv_mul_cancel₀ hn', one_smul]
      _ = _ := by rw [hscale, smul_smul]
  refine ⟨v, μ, hv, ?_, ?_, ?_⟩
  · intro i j hij
    have h := hu i j hij
    change ξ ((Eoff i j : sl (Fin n) ℂ) : A) v = 0 at h
    simpa only [val_Eoff, ite_eq_right hij.ne] using h
  · intro i
    rw [show μ i = δ i + κ from rfl, add_smul, ← hzero]
    exact sub_eq_iff_eq_add.mp (hdiff i)
  · intro i j hij
    simp only [μ, δ, Complex.add_re, Complex.sub_re]
    have h := wsum_re_antitone p hij
    change (wsum p j).re ≤ (wsum p i).re at h
    linarith

private theorem diagonal_highestWeight {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ξ : A →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (μ : Fin n → ℂ)
    (hμ : ∀ i, ξ (Eij i i) v = μ i • v) (b : Fin n → ℂ) :
    ξ (Matrix.diagonal b) v = (∑ i, b i * μ i) • v := by
  rw [← Matrix.sum_single_eq_diagonal, map_sum, LinearMap.sum_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  have h : Matrix.single i i (b i) = b i • Eij i i := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, LinearMap.smul_apply, hμ, smul_smul]

private theorem shifted_pairwise {μ : Fin n → ℂ} (hμ : Antitone (fun i => (μ i).re)) :
    (List.ofFn fun i => μ i + rho n i).Pairwise (fun a b => b.re < a.re) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  simp only [Complex.add_re]
  apply add_lt_add_of_le_of_lt (hμ hij.le)
  have hd : rho n i - rho n j = (j.val : ℂ) - (i.val : ℂ) := by
    unfold rho
    ring
  have hr := congrArg Complex.re hd
  simp only [Complex.sub_re, Complex.natCast_re] at hr
  have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

private theorem upperCharacter_of_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ξ : A →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (hv : v ≠ 0) (wt : Fin n → ℂ)
    (hup : ∀ i j, i < j → ξ (Eij i j) v = 0) (hdiag : ∀ i, ξ (Eij i i) v = wt i • v)
    (z : VermaGL.center n) {s : ℂ} (hs : UniversalEnvelopingAlgebra.lift ℂ ξ z = s • 1) :
    VermaShifted.upperCharacter n wt z = s := by
  have h := VermaShifted.upperCharacter_action n wt (UniversalEnvelopingAlgebra.lift ℂ ξ) v
    (fun i j hij => by
      simpa only [VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply] using (hup i j hij))
    (fun i => by
      simpa only [VermaGL.unitU, UniversalEnvelopingAlgebra.lift_ι_apply] using (hdiag i)) z
  rw [hs, LinearMap.smul_apply, Module.End.one_apply] at h
  exact (smul_left_injective ℂ hv h).symm

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (ξ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- In positive size, finite-dimensional irreducible matrix Lie actions with a
common infinitesimal character are linearly equivalent. -/
def HarrisCompactPlaceUniquenessStatement : Prop :=
  FiniteDimensional ℂ V → FiniteDimensional ℂ W → 0 < n →
    IsIrreducibleLieRepresentation ξ → IsIrreducibleLieRepresentation ψ →
    HasCommonInfinitesimalCharacter ξ ψ →
      ∃ e : V ≃ₗ[ℂ] W, ∀ X v, e (ξ X v) = ψ X (e v)

theorem harrisCompactPlaceUniqueness_statement :
    HarrisCompactPlaceUniquenessStatement ξ ψ := by
  intro hV hW hn hξ hψ hχ
  have := hV
  have := hW
  let _ : Nontrivial V := hξ.1
  let _ : Nontrivial W := hψ.1
  let z₀ : VermaGL.center n := ⟨UniversalEnvelopingAlgebra.ι ℂ (1 : A),
    LieCasimir.ι_mem_center_of_lie_eq_zero 1 (fun X => by
      rw [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self])⟩
  obtain ⟨c, hcξ, hcψ⟩ := hχ z₀
  change UniversalEnvelopingAlgebra.lift ℂ ξ (UniversalEnvelopingAlgebra.ι ℂ (1 : A)) = c • 1 at hcξ
  change UniversalEnvelopingAlgebra.lift ℂ ψ (UniversalEnvelopingAlgebra.ι ℂ (1 : A)) = c • 1 at hcψ
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hcξ hcψ
  obtain ⟨v, μ, hv, hvup, hvdiag, hμ⟩ := exists_matrix_highestWeight hn ξ c hcξ
  obtain ⟨w, ν, hw, hwup, hwdiag, hν⟩ := exists_matrix_highestWeight hn ψ c hcψ
  have hchar : VermaShifted.upperCharacter n μ = VermaShifted.upperCharacter n ν := by
    ext z
    obtain ⟨s, hsξ, hsψ⟩ := hχ z
    exact (upperCharacter_of_scalar ξ v hv μ hvup hvdiag z hsξ).trans
      (upperCharacter_of_scalar ψ w hw ν hwup hwdiag z hsψ).symm
  have hperm := (VermaShifted.upperCharacter_eq_iff n μ ν).mp hchar
  let _ : Std.Antisymm (fun a b : ℂ => b.re < a.re) :=
    ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  have hordered := List.Perm.eq_of_pairwise' (shifted_pairwise hμ) (shifted_pairwise hν) hperm
  have hμν : μ = ν := funext fun i => add_right_cancel (congrFun (List.ofFn_injective hordered) i)
  subst ν
  let diag : Fin n → ℂ := fun i => -(i.val : ℂ)
  let H := Matrix.diagonal diag
  let g : Fin n × Fin n → ℝ := fun p => (p.2.val : ℝ) - p.1.val
  let l := LieWeightProjection.weightOrderedIndices (fun p => -g p)
  let e := List.Nodup.getEquivOfForallMemList l
    (LieWeightProjection.weightOrderedIndices_nodup (fun p => -g p))
    (LieWeightProjection.mem_weightOrderedIndices (fun p => -g p))
  let B := (Matrix.stdBasis ℂ (Fin n) (Fin n)).reindex e.symm
  have hB (k : Fin l.length) : B k = Eij (e k).1 (e k).2 := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Matrix.stdBasis_eq_single ℂ (e k).1 (e k).2
  have hmono : Monotone (g ∘ e) := by
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · have hpair := LieWeightProjection.weightOrderedIndices_pairwise (fun p => -g p)
      exact neg_le_neg_iff.mp (List.pairwise_iff_getElem.mp hpair i j i.isLt j.isLt h)
    · rfl
  have hbracket (k : Fin l.length) : ⁅H, B k⁆ = ((g ∘ e) k : ℂ) • B k := by
    rw [hB, LieRing.of_associative_ring_bracket]
    ext a b
    simp only [H, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
    by_cases ha : (e k).1 = a <;> by_cases hb : (e k).2 = b
    · subst a
      subst b
      simp [diag, g]
      ring
    all_goals simp [ha, hb]
  have hscalar (k : Fin l.length) (hk : 0 ≤ (g ∘ e) k) :
      ∃ s : ℂ, ξ (B k) v = s • v ∧ ψ (B k) w = s • w := by
    have hp : (e k).1 ≤ (e k).2 := by
      have h := sub_nonneg.mp hk
      exact_mod_cast h
    rw [hB]
    rcases lt_or_eq_of_le hp with h | h
    · exact ⟨0, by simpa only [zero_smul] using hvup _ _ h,
        by simpa only [zero_smul] using hwup _ _ h⟩
    · rw [h]
      exact ⟨μ (e k).2, hvdiag _, hwdiag _⟩
  obtain ⟨T, _, hT⟩ := exists_intertwiner_of_matching_highest_vectors ξ ψ hξ hψ v w hv hw
    H (∑ i, diag i * μ i) (diagonal_highestWeight ξ v μ hvdiag diag)
    (diagonal_highestWeight ψ w μ hwdiag diag) B (g ∘ e) hmono hbracket hscalar
  exact ⟨T, hT⟩

end Langlands.Shimura.KottwitzReal
