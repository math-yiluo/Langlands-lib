import Langlands.Global.AdelicWavePacketRapidDecaySiegelReduction

/-! # Right translation of the logarithmic height on `[G]`

`σ_{[G]}(y g) ≤ σ_{[G]}(y) + log max(1, ‖g‖)` for the normalized height `‖·‖` of a matrix
representation, with `σ_{[G]} = rationalLogHeight`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The shift `log max(1, ‖g‖)` of the logarithmic height under right translation by `g`, for
the scalar multiple `RepresentationGrowth.adelicHeight` of the source norm. -/
def logHeightShift {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (g : AdelicGroupPoints F G) :
    ℝ :=
  Real.log (max 1 (RepresentationGrowth.adelicHeight F G rho g))

theorem logHeightShift_nonneg {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (g : AdelicGroupPoints F G) : 0 ≤ logHeightShift rho g :=
  Real.log_nonneg (le_max_left _ _)

theorem rationalLogHeight_mk_eq {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (g : AdelicGroupPoints F G) :
    rationalLogHeight F G rho (LeftCosetSpace.mk (rationalSubgroup F G) g) =
      1 + Real.log (max 1 (⨅ r : rationalSubgroup F G,
        RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * g))) := by
  obtain ⟨q, hq, hout⟩ := out_mk_eq_rational_mul (F := F) (G := G) g
  have hinf : (⨅ r : rationalSubgroup F G, RepresentationGrowth.adelicSourceNorm F G rho
      ((r : AdelicGroupPoints F G) * (q * g))) = ⨅ r : rationalSubgroup F G,
        RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * g) := by
    refine (Equiv.mulRight (⟨q, hq⟩ : rationalSubgroup F G)).iInf_congr fun r => ?_
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]
  unfold rationalLogHeight
  rw [hout, hinf]

theorem bddBelow_adelicSourceNorm {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (g : AdelicGroupPoints F G) :
    BddBelow (Set.range fun r : rationalSubgroup F G =>
      RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * g)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨RepresentationGrowth.adelicSourceNorm F G rho 1, ?_⟩
    rintro _ ⟨r, rfl⟩
    apply le_of_eq
    simp only [RepresentationGrowth.adelicSourceNorm]
    congr 1
    exact Subsingleton.elim _ _
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (RepresentationGrowth.adelicSourceNorm_pos F G rho hN _).le

/-- Right translation by `g` raises the logarithmic height by at most `log max(1, ‖g‖)`. -/
theorem rationalLogHeight_mk_mul_le {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (x g : AdelicGroupPoints F G) :
    rationalLogHeight F G rho (LeftCosetSpace.mk (rationalSubgroup F G) (x * g)) ≤
      rationalLogHeight F G rho (LeftCosetSpace.mk (rationalSubgroup F G) x) +
        logHeightShift rho g := by
  rw [rationalLogHeight_mk_eq, rationalLogHeight_mk_eq]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hconst : ∀ a b : AdelicGroupPoints F G,
        RepresentationGrowth.adelicSourceNorm F G rho a =
          RepresentationGrowth.adelicSourceNorm F G rho b := by
      intro a b
      simp only [RepresentationGrowth.adelicSourceNorm]
      congr 1
      exact Subsingleton.elim _ _
    have heq : (⨅ r : rationalSubgroup F G, RepresentationGrowth.adelicSourceNorm F G rho
        ((r : AdelicGroupPoints F G) * (x * g))) = ⨅ r : rationalSubgroup F G,
          RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * x) :=
      iInf_congr fun r => hconst _ _
    rw [heq]
    linarith [logHeightShift_nonneg rho g]
  · set A := ⨅ r : rationalSubgroup F G,
      RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * x)
    set B := RepresentationGrowth.adelicHeight F G rho g
    have hB : 1 ≤ B := RepresentationGrowth.one_le_adelicHeight F G rho hN g
    have hBpos : 0 < B := lt_of_lt_of_le one_pos hB
    have hA : 0 ≤ A := le_ciInf fun r => (RepresentationGrowth.adelicSourceNorm_pos F G rho hN _).le
    have hscalar : 0 < (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult) := by
      have : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    have hpoint : ∀ r : rationalSubgroup F G,
        RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * (x * g)) ≤
          RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * x) * B := by
      intro r
      have hmul := RepresentationGrowth.adelicHeight_mul_le F G rho hN
        ((r : AdelicGroupPoints F G) * x) g
      rw [RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm F G rho
          ((r : AdelicGroupPoints F G) * x * g),
        RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm F G rho
          ((r : AdelicGroupPoints F G) * x)] at hmul
      rw [← mul_assoc]
      have h2 : (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult) *
          RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * x * g) ≤
        (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult) *
          (RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * x) * B) := by
        calc _ ≤ _ := hmul
          _ = _ := by ring
      exact le_of_mul_le_mul_left h2 hscalar
    have hinf : (⨅ r : rationalSubgroup F G, RepresentationGrowth.adelicSourceNorm F G rho
        ((r : AdelicGroupPoints F G) * (x * g))) ≤ A * B := by
      have hle : ∀ r : rationalSubgroup F G, (⨅ r : rationalSubgroup F G,
          RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * (x * g))) / B
            ≤ RepresentationGrowth.adelicSourceNorm F G rho ((r : AdelicGroupPoints F G) * x) := by
        intro r
        rw [div_le_iff₀ hBpos]
        exact (ciInf_le (bddBelow_adelicSourceNorm rho (x * g)) r).trans (hpoint r)
      have := le_ciInf hle
      rwa [div_le_iff₀ hBpos] at this
    have hmax : max 1 (⨅ r : rationalSubgroup F G, RepresentationGrowth.adelicSourceNorm F G rho
        ((r : AdelicGroupPoints F G) * (x * g))) ≤ max 1 A * max 1 B := by
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
      · exact hinf.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) hBpos.le
          (zero_le_one.trans (le_max_left _ _)))
    have h1 : 0 < max 1 (⨅ r : rationalSubgroup F G, RepresentationGrowth.adelicSourceNorm F G rho
        ((r : AdelicGroupPoints F G) * (x * g))) := lt_max_of_lt_left one_pos
    have hlog := Real.log_le_log h1 hmax
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    unfold logHeightShift
    linarith

/-- The inverse estimate: `σ(x) ≤ σ(x g) + log max(1, ‖g⁻¹‖)`. -/
theorem rationalLogHeight_mk_le_mul {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (x g : AdelicGroupPoints F G) :
    rationalLogHeight F G rho (LeftCosetSpace.mk (rationalSubgroup F G) x) ≤
      rationalLogHeight F G rho (LeftCosetSpace.mk (rationalSubgroup F G) (x * g)) +
        logHeightShift rho g⁻¹ := by
  simpa only [mul_inv_cancel_right] using rationalLogHeight_mk_mul_le rho (x * g) g⁻¹

end Langlands.Global
