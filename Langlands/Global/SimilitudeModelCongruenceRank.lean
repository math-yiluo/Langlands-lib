import Langlands.Global.SimilitudeModelResidueMass

/-! # Lie rank from deep congruence masses -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Module
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.GroupScheme.IntegralModel

universe u v

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [HenselianLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

local notation "k" => IsLocalRing.ResidueField R

/-- The Lie module of a smooth affine model over a local ring is finite free. -/
def smoothLieBasis (hM : M.IsSmooth) : Basis (Fin (finrank R M.LieModule)) R M.LieModule := by
  let : Smooth M.group.X.hom := hM
  let : Module.Finite R M.LieModule := Lie.finite_lieKernel_of_smooth M.group
  let : Module.Projective R M.LieModule := Lie.projective_lieKernel_of_smooth M.group
  let : Module.Free R M.LieModule := Module.free_of_flat_of_isLocalRing
  exact Module.finBasis R M.LieModule

variable [IsAffineHom G.X.hom] {H : Type v} [Group H] [MeasurableSpace H] [MeasurableMul H]
  [Finite (IsLocalRing.ResidueField R)]

/-- If sufficiently deep congruence levels have masses \(q^{-d(n+1)}\), then the
Lie module has rank \(d\), by the index of two successive deep levels. -/
theorem finrank_LieModule_of_eventually_measure_congruenceSubgroupAt
    (hM : M.IsSmooth) (hprincipal : (IsLocalRing.maximalIdeal R).IsPrincipal)
    (hne : IsLocalRing.maximalIdeal R ≠ ⊥) (d : ℕ)
    (f : rationalPoints G →* H) (hf : Function.Injective f)
    (mass : Measure H) [mass.IsMulLeftInvariant]
    (hJ : ∀ n : ℕ, MeasurableSet ((M.congruenceSubgroupAt n.succPNat).map f : Set H))
    (hm : ∀ᶠ n : ℕ in atTop,
      mass ((M.congruenceSubgroupAt n.succPNat).map f : Set H) =
        (((Nat.card k : ℝ≥0∞) ^ d)⁻¹) ^ (n + 1)) :
    finrank R M.LieModule = d := by
  let J (n : ℕ) := (M.congruenceSubgroupAt n.succPNat).map f
  let q := Nat.card k
  let e := finrank R M.LieModule
  change ∀ᶠ n : ℕ in atTop, mass (J n : Set H) = (((q : ℝ≥0∞) ^ d)⁻¹) ^ (n + 1) at hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hm
  have hle : J (N + 1) ≤ J N :=
    Subgroup.map_mono (M.congruenceSubgroupAt_antitone (Nat.le_succ (N + 1)))
  have hindex : (J (N + 1)).relIndex (J N) = q ^ e := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ hf]
    simpa only [Nat.succPNat_coe] using
      M.relIndex_congruenceSubgroupAt_succ hM hprincipal hne (M.smoothLieBasis hM) N.succPNat
  have hq : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  let : (J (N + 1)).IsFiniteRelIndex (J N) :=
    Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero.mpr (hindex ▸ pow_ne_zero e hq0)
  have hmass := Langlands.Shimura.AlgebraInvolution.relIndex_mul_measure_of_le
    (J (N + 1)) (J N) hle (hJ (N + 1)) (hJ N) mass
  rw [hindex, hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at hmass
  have hr := congrArg ENNReal.toReal hmass
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Nat.cast_pow] at hr
  let D := (q : ℝ) ^ d
  have hD : D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq0)
  have hc : D * D⁻¹ ^ (N + 1 + 1) = D⁻¹ ^ (N + 1) := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have he : (q : ℝ) ^ e = (q : ℝ) ^ d :=
    mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hD)) (hr.trans hc.symm)
  apply Nat.pow_right_injective hq
  exact_mod_cast he

/-- The deep mass formula and the residue point count determine the integral
point mass. The Lie rank is recovered from the same deep mass formula. -/
theorem measure_integralPoints_of_eventually_measure_congruenceSubgroupAt
    (hM : M.IsSmooth) (hprincipal : (IsLocalRing.maximalIdeal R).IsPrincipal)
    (hne : IsLocalRing.maximalIdeal R ≠ ⊥) (d : ℕ)
    [Finite (rationalPoints M.specialFibre)]
    (f : rationalPoints G →* H) (hf : Function.Injective f)
    (mass : Measure H) [mass.IsMulLeftInvariant]
    (hU : MeasurableSet (M.integralPoints.map f : Set H))
    (hJ : ∀ n : ℕ, MeasurableSet ((M.congruenceSubgroupAt n.succPNat).map f : Set H))
    (hm : ∀ᶠ n : ℕ in atTop,
      mass ((M.congruenceSubgroupAt n.succPNat).map f : Set H) =
        (((Nat.card k : ℝ≥0∞) ^ d)⁻¹) ^ (n + 1)) :
    mass (M.integralPoints.map f : Set H) = M.normalizedResiduePointCount d := by
  have h := M.finrank_LieModule_of_eventually_measure_congruenceSubgroupAt
    hM hprincipal hne d f hf mass hJ hm
  let b := (M.smoothLieBasis hM).reindex (finCongr h)
  obtain ⟨n, hn⟩ := hm.exists
  exact M.measure_integralPoints_of_measure_congruenceSubgroupAt
    hM hprincipal hne b n f hf rfl rfl (hJ n) hU mass hn

end Langlands.GroupScheme.IntegralModel
