import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Finite generation of closed invariant subspaces at finite index -/

noncomputable section

open Function Set
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (ρ : G →* (V →L[ℂ] V)) (hρ : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
  (H : Subgroup G)

omit [CompleteSpace V] in
include hρ in
private theorem commute_orthogonalProjection (C : Submodule ℂ V)
    [C.HasOrthogonalProjection] (hC : ∀ g ∈ H, ∀ v ∈ C, ρ g v ∈ C) {g : G} (hg : g ∈ H) :
    Commute Cᗮ.starProjection (ρ g) := by
  have h (v : V) : C.starProjection (ρ g v) = ρ g (C.starProjection v) := by
    apply C.eq_starProjection_of_mem_of_inner_eq_zero (hC g hg _ (C.starProjection_apply_mem _))
    intro w hw
    have he : ρ g (ρ g⁻¹ w) = w := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [← map_sub, ← he, hρ]
    exact C.starProjection_inner_eq_zero _ _ (hC g⁻¹ (H.inv_mem hg) w hw)
  apply ContinuousLinearMap.ext
  intro v
  change Cᗮ.starProjection (ρ g v) = ρ g (Cᗮ.starProjection v)
  rw [C.starProjection_orthogonal_val, C.starProjection_orthogonal_val, map_sub, h]

private def quotientConjugate (P : V →L[ℂ] V) (hP : ∀ g ∈ H, Commute P (ρ g)) :
    G ⧸ H → (V →L[ℂ] V) :=
  Quotient.lift (fun g ↦ ρ g * P * ρ g⁻¹) fun g k hgk ↦ by
    let a := g⁻¹ * k
    have ha : a ∈ H := (QuotientGroup.leftRel_apply).mp hgk
    have hk : k = g * a := (mul_inv_cancel_left g k).symm
    have hc : ρ a * P * ρ a⁻¹ = P := by
      rw [← (hP a ha).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    change ρ g * P * ρ g⁻¹ = ρ k * P * ρ k⁻¹
    rw [hk]
    simp only [mul_inv_rev, map_mul]
    symm
    calc
      _ = ρ g * (ρ a * P * ρ a⁻¹) * ρ g⁻¹ := by simp only [mul_assoc]
      _ = ρ g * P * ρ g⁻¹ := by rw [hc]

omit [CompleteSpace V] in
private theorem quotientConjugate_mk (P : V →L[ℂ] V) (hP : ∀ g ∈ H, Commute P (ρ g)) (g : G) :
    quotientConjugate ρ H P hP (QuotientGroup.mk g) = ρ g * P * ρ g⁻¹ := rfl

omit [CompleteSpace V] in
private theorem quotientConjugate_smul (P : V →L[ℂ] V) (hP : ∀ g ∈ H, Commute P (ρ g))
    (g : G) (q : G ⧸ H) :
    quotientConjugate ρ H P hP (g • q) = ρ g * quotientConjugate ρ H P hP q * ρ g⁻¹ := by
  refine QuotientGroup.induction_on q fun k ↦ ?_
  change ρ (g * k) * P * ρ (g * k)⁻¹ = ρ g * (ρ k * P * ρ k⁻¹) * ρ g⁻¹
  simp only [mul_inv_rev, map_mul, mul_assoc]

/-- In a topologically irreducible unitary representation, any dense set
contains finitely many vectors that generate the Hilbert space as a closed
invariant subspace for the chosen finite-index subgroup. -/
def IsFinitelyGeneratedAtFiniteIndex [TopologicalSpace G] (S : Set V) : Prop :=
  ∃ T : Finset V, (T : Set V) ⊆ S ∧ ∀ C : Submodule ℂ V,
    IsClosed (C : Set V) → (∀ g ∈ H, ∀ v ∈ C, ρ g v ∈ C) →
    (T : Set V) ⊆ C → C = ⊤

include hρ in
theorem isFinitelyGeneratedAtFiniteIndex [TopologicalSpace G] [Finite (G ⧸ H)]
    (hirr : IsTopologicallyIrreducible ρ) {S : Set V} (hS : Dense S) :
    IsFinitelyGeneratedAtFiniteIndex ρ H S := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let : Nontrivial V := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let n := Fintype.card (G ⧸ H)
  let ε := ‖v‖ / ((n : ℝ) + 1)
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hvp hnp
  choose w hw hnear using fun q : G ⧸ H ↦
    Metric.mem_closure_iff.mp (hS (ρ q.out⁻¹ v)) ε hε
  refine ⟨Finset.univ.image w, ?_, fun C hC hInv hT ↦ ?_⟩
  · intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact hw q
  let : CompleteSpace C := hC.completeSpace_coe
  let P := Cᗮ.starProjection
  have hP (g : G) (hg : g ∈ H) : Commute P (ρ g) :=
    commute_orthogonalProjection ρ hρ H C hInv hg
  let B := quotientConjugate ρ H P hP
  let A := ∑ q, B q
  have hA (g : G) : Commute A (ρ g) := by
    have he : ρ g * A * ρ g⁻¹ = A := calc
      _ = ∑ q, ρ g * B q * ρ g⁻¹ := by simp only [A, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ q : G ⧸ H, B (g • q) :=
        Finset.sum_congr rfl fun q _ ↦ (quotientConjugate_smul ρ H P hP g q).symm
      _ = A := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) B
    change A * ρ g = ρ g * A
    calc
      _ = (ρ g * A * ρ g⁻¹) * ρ g := by rw [he]
      _ = _ := by rw [mul_assoc (ρ g * A), ← map_mul, inv_mul_cancel, map_one, mul_one]
  obtain ⟨c, hc⟩ := exists_eq_scalar_of_unitary_commute ρ hρ hirr A hA
  have hB (q : G ⧸ H) (u : V) : B q u = ρ q.out (P (ρ q.out⁻¹ u)) := by
    have h := quotientConjugate_mk ρ H P hP q.out
    rw [QuotientGroup.out_eq'] at h
    exact congrArg (fun L : V →L[ℂ] V ↦ L u) h
  have hnorm (g : G) (u : V) : ‖ρ g u‖ = ‖u‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hlow (q : G ⧸ H) : ‖B q v‖ ≤ ε := by
    have hwC : w q ∈ C := hT (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
    have hpw : P (w q) = 0 := by
      change Cᗮ.starProjection (w q) = 0
      rw [C.starProjection_orthogonal_val, C.starProjection_eq_self_iff.mpr hwC, sub_self]
    rw [hB, hnorm, ← sub_zero (P (ρ q.out⁻¹ v)), ← hpw, ← map_sub]
    exact ((Cᗮ).norm_starProjection_apply_le _).trans (by simpa only [dist_eq_norm] using (hnear q).le)
  have hAv : ‖A v‖ < ‖v‖ := calc
    _ = ‖∑ q, B q v‖ := by dsimp [A]; rw [sum_apply]
    _ ≤ ∑ q, ‖B q v‖ := norm_sum_le _ _
    _ ≤ (n : ℝ) * ε := by
      simpa only [n, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
        (Finset.sum_le_sum (s := Finset.univ) fun q _ ↦ hlow q)
    _ < ‖v‖ := by
      rw [show (n : ℝ) * ε = (n : ℝ) * ‖v‖ / ((n : ℝ) + 1) by simp [ε, mul_div_assoc]]
      exact (div_lt_iff₀ hnp).mpr (by nlinarith)
  have hsmall : ‖c‖ < 1 := by
    rw [hc, smul_apply, ContinuousLinearMap.id_apply, norm_smul] at hAv
    exact (mul_lt_mul_iff_left₀ hvp).mp (by simpa only [one_mul] using hAv)
  apply (Submodule.orthogonal_eq_bot_iff).mp
  apply (Submodule.eq_bot_iff Cᗮ).mpr
  intro u hu
  by_contra hu0
  have hib (q : G ⧸ H) : ⟪u, B q u⟫_ℂ = ⟪P (ρ q.out⁻¹ u), P (ρ q.out⁻¹ u)⟫_ℂ := by
    have he : ρ q.out (ρ q.out⁻¹ u) = u := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    calc
      _ = ⟪ρ q.out (ρ q.out⁻¹ u), ρ q.out (P (ρ q.out⁻¹ u))⟫_ℂ := by rw [hB, he]
      _ = ⟪ρ q.out⁻¹ u, P (ρ q.out⁻¹ u)⟫_ℂ := hρ _ _ _
      _ = _ := by
        have hfix : P (P (ρ q.out⁻¹ u)) = P (ρ q.out⁻¹ u) :=
          (Cᗮ).starProjection_eq_self_iff.mpr ((Cᗮ).starProjection_apply_mem _)
        have h := (Cᗮ).inner_starProjection_left_eq_right (ρ q.out⁻¹ u) (P (ρ q.out⁻¹ u))
        change _ = ⟪ρ q.out⁻¹ u, P (P (ρ q.out⁻¹ u))⟫_ℂ at h
        rw [hfix] at h
        exact h.symm
  have hnonneg (q : G ⧸ H) : 0 ≤ (⟪u, B q u⟫_ℂ).re := by
    rw [hib, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hAinner : (∑ q, (⟪u, B q u⟫_ℂ).re) = c.re * ‖u‖ ^ 2 := by
    change (∑ q, Complex.reCLM ⟪u, B q u⟫_ℂ) = _
    rw [← map_sum, ← inner_sum]
    have h : (∑ q, B q u) = A u := by dsimp [A]; rw [sum_apply]
    rw [h, hc]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.mul_re]
  let q₀ : G ⧸ H := QuotientGroup.mk (1 : G)
  have heq : B q₀ u = u := by
    change quotientConjugate ρ H P hP (QuotientGroup.mk 1) u = u
    rw [quotientConjugate_mk, inv_one, map_one, one_mul, mul_one]
    exact (Cᗮ).starProjection_eq_self_iff.mpr hu
  have hge : ‖u‖ ^ 2 ≤ c.re * ‖u‖ ^ 2 := calc
    _ = (⟪u, B q₀ u⟫_ℂ).re := by
      rw [heq, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    _ ≤ ∑ q, (⟪u, B q u⟫_ℂ).re :=
      Finset.single_le_sum (fun q _ ↦ hnonneg q) (Finset.mem_univ q₀)
    _ = _ := hAinner
  have hz : 1 ≤ c.re := (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hu0))).mp (by
    simpa only [one_mul] using hge)
  exact (not_le_of_gt hsmall) (hz.trans (Complex.re_le_norm c))

end Langlands.Archimedean
