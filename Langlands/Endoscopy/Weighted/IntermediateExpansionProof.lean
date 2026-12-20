import Langlands.Endoscopy.Weighted.OrbitIntegrability
import Langlands.Endoscopy.Weighted.ChamberWeightProof

/-! # Logarithmic expansion of projected Levi weights -/

noncomputable section
open Classical Filter Module

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight

universe t m e

section Heights

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Finset E} {a L : Submodule ℝ E}

/-- The lift of a chamber depends only on the two spaces and the root set. -/
private lemma lift_chambers (hΦ : IsRootSet Φ) (hLa : L ≤ a) :
    ∃ P : Finset E → Finset E, ∀ Q ∈ parabolics Φ L, P Q ∈ parabolics Φ a ∧
      ∀ (G : Finset E → L) (H : Finset E → a), HeightsUnder Φ Φ L a G H →
        G Q = L.orthogonalProjectionOnto (H (P Q) : E) := by
  have hex : ∀ Q ∈ parabolics Φ L, ∃ P ∈ parabolics Φ a,
      ∀ (G : Finset E → L) (H : Finset E → a), HeightsUnder Φ Φ L a G H →
        G Q = L.orthogonalProjectionOnto (H P : E) := by
    intro Q hQ
    obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.mp hQ).2
    obtain ⟨P, hP, hsub⟩ := exists_parabolic_posSet_subset hΦ (hLa hh.1)
    refine ⟨P, hP, fun G H hu => ?_⟩
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact hu h hh P hP hsub
  choose! P hP hu using hex
  exact ⟨P, fun Q hQ => ⟨hP Q hQ, hu Q hQ⟩⟩

/-- At a fixed displacement the projected correction is constant in the
integration variables. Include it with the extra argument `exp 1`. -/
private lemma projected_expansion (hΦ : IsRootSet Φ) (hL : IsLeviSpace Φ L) (hLa : L ≤ a)
    {Ω J : Type} [Fintype Ω] [Fintype J] (Y : Finset E → Ω → a) (α : J → E) (t : J → ℝ) :
    ∃ c : (Fin (finrank ℝ (relativeSpace Φ L)) → Option Ω) → ℂ,
      ∀ (v : Ω → ℝ) (G : Finset E → L) (H : Finset E → a) (z : a),
        IsPositiveOrthogonalSet Φ L (-G) → HeightsUnder Φ Φ L a G H →
        (∀ P ∈ parabolics Φ a, modified a H α t P = z + ∑ ω, Real.log (v ω) • Y P ω) →
        twistedWeight Φ L G = ∑ p, c p * ((∏ j, (p j).elim 1 (fun ω => Real.log (v ω))) : ℝ) := by
  obtain ⟨P, hP⟩ := lift_chambers hΦ hLa
  let π : a →ₗ[ℝ] L := L.orthogonalProjectionOnto.toLinearMap.comp a.subtype
  let δ (T : Finset E) := ∑ i, (t i / 2) • restrictedRoot a (if α i ∈ T then α i else -α i)
  let Z (Q : Finset E) (i : Option Ω) := i.elim (π (δ (P Q))) (fun ω => π (Y (P Q) ω))
  obtain ⟨c, hc⟩ := logExpansion E Φ L hΦ hL (Option Ω) Z
  refine ⟨c, ?_⟩
  intro v G H z hG hu hm
  let u (i : Option Ω) := i.elim (Real.exp 1) v
  have hcoord : ∀ Q ∈ parabolics Φ L, G Q = π z + ∑ i, Real.log (u i) • Z Q i := by
    intro Q hQ
    obtain ⟨ht, he⟩ := hP Q hQ
    have h : H (P Q) - δ (P Q) = z + ∑ ω, Real.log (v ω) • Y (P Q) ω := hm _ ht
    have hproj : G Q = π (H (P Q)) := he G H hu
    rw [hproj, sub_eq_iff_eq_add.mp h, map_add, map_add, map_sum, Fintype.sum_option]
    simp [u, Z, add_comm, add_left_comm]
  rw [hc u G (π z) (isFamily_heightFamily hG) hcoord]
  refine Finset.sum_congr rfl fun p _ => congrArg (c p * ·) (congrArg Complex.ofReal ?_)
  unfold logWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  cases h : p j <;> simp [Function.comp_apply, h, u]

end Heights

/-- The individual weights have finite logarithmic expansions even when the
coefficients of those expansions vary with the central point. -/
theorem intermediateExpansion : IntermediateExpansionStatement.{t,m,e} := by
  intro F _ _ _ _ I _ S R D C E _ _ _ Φ a hΦ ha A hA
  obtain ⟨Y, hY⟩ := hA
  filter_upwards [hY] with b hb L
  obtain ⟨hLa, hL⟩ := (mem_leviSpaces_iff hΦ ha L.val).mp L.property
  obtain ⟨c, hc⟩ := projected_expansion hΦ hL hLa Y A.α (parameters A.χ A.c b)
  refine ⟨c, ?_⟩
  filter_upwards [hb] with y hy
  filter_upwards [hy] with x hx
  filter_upwards [hx] with n hn hne
  obtain ⟨H, z, _, hG, hm⟩ := hn hne
  exact hc (C.values b x n) (A.G L b x n) H z (hG L).1 (hG L).2 hm

end Langlands.Endoscopy.Weighted.Unramified
