import Langlands.Representation.RealReductive.UnitaryLieCollisionValues
import Langlands.Representation.RealReductive.UnitaryRankOneCartanOrbitalIntegral
import Langlands.Representation.RealReductive.UnitaryRankOneWeightedElliptic

/-!
# The elliptic Lie orbital derivative at the identity of \(U(1,1)\)
-/

open Filter Function Langlands.Shimura.KottwitzReal MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Matrix.Norms.Operator NNReal Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Unique ι] [Fintype ι] [DecidableEq ι]

local notation "A" => ProductMatrices ι 2
local notation "Angles" => TorusAngles ι 2
local notation "sig" => (fun _ : ι => 1)
local notation "G" => productUnitaryGroup ι 2 sig
local notation "L" => (unitaryRankOneCartanLine (ι := ι))
local notation "D" => collisionDerivative ι 2 (0 : Angles)

/-- The trace-normalized identity value of the Lie orbital derivative in
a singleton product of signature \((1,1)\). -/
def unitaryRankOneCollisionLimit (F : A → ℂ) : ℂ :=
  -((2 * Real.pi : ℝ) : ℂ) ^ 3 * Complex.I * F 0

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem rankOneCartanLine_regular {t : ℝ} (ht : t ≠ 0) :
    ∀ i : ι, Injective fun k : Fin 2 => L t (i, k) := by
  intro i a b hab
  fin_cases a <;> fin_cases b <;> simp [unitaryRankOneCartanLine] at hab ⊢
  all_goals exact ht (by linarith)

omit [DecidableEq ι] in
theorem unitaryLieVandermonde_rankOneCartanLine (t : ℝ) :
    unitaryLieVandermonde (L t) = 2 * (t : ℂ) * Complex.I := by
  simp [unitaryLieVandermonde, Fin.prod_univ_two, unitaryRankOneCartanLine]
  ring

omit [DecidableEq ι] in
private theorem collisionRoots_rankOne_zero :
    collisionRoots ι 2 (0 : Angles) = {(default, 0, 1)} := by
  ext ⟨i, a, b⟩
  have hi : i = default := Subsingleton.elim _ _
  subst i
  fin_cases a <;> fin_cases b <;> simp [collisionRoots]

theorem collisionDerivative_rankOne_zero (f : Angles → ℂ) (θ : Angles) :
    D f θ = fderiv ℝ f θ (L 1) := by
  let r : ι × Fin 2 × Fin 2 := (default, 0, 1)
  have hr : rootDirection ι 2 r = L 1 := by
    ext ⟨i, k⟩
    have hi : i = default := Subsingleton.elim _ _
    subst i
    fin_cases k <;> simp [r, rootDirection, unitaryRankOneCartanLine]
  suffices ∀ s : Finset (ι × Fin 2 × Fin 2), s = {r} →
      iteratedFDeriv ℝ s.card f θ (fun j => rootDirection ι 2 (s.equivFin.symm j)) =
        fderiv ℝ f θ (L 1) from
    this _ collisionRoots_rankOne_zero
  intro s hs
  subst s
  have harg (j : Fin ({r} : Finset (ι × Fin 2 × Fin 2)).card) :
      rootDirection ι 2 (({r} : Finset (ι × Fin 2 × Fin 2)).equivFin.symm j) = L 1 := by
    rw [Finset.mem_singleton.mp (({r} : Finset (ι × Fin 2 × Fin 2)).equivFin.symm j).property, hr]
  simp_rw [harg]
  rw [Finset.card_singleton, iteratedFDeriv_one_apply]

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem rankOneCartanLine_neg_mem_chamber {t : ℝ} (ht : t < 0) :
    L t ∈ unitaryLieAngleChamber (fun _ : ι => Equiv.refl (Fin 2)) := by
  intro i a b hab
  fin_cases a <;> fin_cases b <;> simp [unitaryRankOneCartanLine] at hab ⊢
  linarith

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem rankOneCartanLine_pos_mem_chamber {t : ℝ} (ht : 0 < t) :
    L t ∈ unitaryLieAngleChamber (fun _ : ι => Equiv.swap (0 : Fin 2) 1) := by
  intro i a b hab
  fin_cases a <;> fin_cases b <;> simp [unitaryRankOneCartanLine] at hab ⊢
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem rankOne_chamber_cases (w : ι → Equiv.Perm (Fin 2)) :
    w = (fun _ => Equiv.refl (Fin 2)) ∨ w = (fun _ => Equiv.swap (0 : Fin 2) 1) := by
  have hcases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hcases (w default 0) with h₀ | h₀
  · have h₁ : w default 1 = 1 := by
      rcases hcases (w default 1) with h | h
      · exact (by have := (w default).injective (h₀.trans h.symm); simp at this)
      · exact h
    left
    funext i
    have hi : i = default := Subsingleton.elim _ _
    subst i
    exact Equiv.ext (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
  · have h₁ : w default 1 = 0 := by
      rcases hcases (w default 1) with h | h
      · exact h
      · have := (w default).injective (h₀.trans h.symm)
        simp at this
    right
    funext i
    have hi : i = default := Subsingleton.elim _ _
    subst i
    apply Equiv.ext
    exact Fin.forall_fin_two.2 ⟨by simpa using h₀, by simpa using h₁⟩

omit [Unique ι] [Fintype ι] [DecidableEq ι] in
private theorem tendsto_rankOneCartanLine_chamber {s : Set ℝ} {w : ι → Equiv.Perm (Fin 2)}
    (hs : ∀ t ∈ s, L t ∈ unitaryLieAngleChamber w) :
    Tendsto L (𝓝[s] (0 : ℝ)) (𝓝[unitaryLieAngleChamber w] (0 : Angles)) := by
  have h := (L : ℝ →ₗ[ℝ] Angles).continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at h
  exact tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono hs⟩

private theorem rankOneNormalizedOrbitIntegral_representative {t : ℝ} (ht : t ≠ 0)
    (f : ℝ × ℂ → ℂ) :
    rankOneNormalizedOrbitIntegral 1 (rankOneEllipticRepresentative t) f =
      rankOneNormalizedOrbitIntegral 1 (t, 0) f := by
  unfold rankOneNormalizedOrbitIntegral
  have h : rankOneQuadraticForm (-1) (t, 0) = t ^ 2 := by simp [rankOneQuadraticForm]
  change (Real.sqrt |rankOneQuadraticForm (-1) (rankOneEllipticRepresentative t)|)⁻¹ •
      (∫ y in rankOneOrbit 1 (rankOneEllipticRepresentative t),
        f y ∂rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) (rankOneEllipticRepresentative t))) =
    (Real.sqrt |rankOneQuadraticForm (-1) (t, 0)|)⁻¹ •
      (∫ y in rankOneOrbit 1 (t, 0), f y ∂rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) (t, 0)))
  rw [h, rankOneQuadraticForm_ellipticRepresentative, rankOneOrbit_ellipticRepresentative ht]

private theorem weightedLieOrbital_rankOneCartanLine (μ : Measure G) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) 1)
    {F : A → ℂ} (hF : Continuous F) (hS : HasCompactSupport F) {t : ℝ} (ht : t ≠ 0) :
    unitaryWeightedLieOrbital μ F (L t) =
      (((2 * Real.pi : ℝ) : ℂ) ^ 2 * (2 * Complex.I)) *
        unitaryRankOneWeightedElliptic (F ∘ unitaryRankOneTestMap) t := by
  rw [unitaryWeightedLieOrbital, unitaryLieVandermonde_rankOneCartanLine,
    unitaryLieTorusOrbitGroupIntegral_rankOneCartanLine μ hμ hF hS ht,
    rankOneNormalizedOrbitIntegral_representative ht, unitaryRankOneWeightedElliptic]
  simp only [Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The identity limit of the top derivative is common to both regular
chambers of the singleton product of signature \((1,1)\). -/
theorem tendsto_unitaryRankOneCollisionLimit (μ : Measure G) [IsHaarMeasure μ]
    (hμ : HasTraceDensity ι 2 μ (unitaryMatrices ι 2 sig) (unitaryLie ι 2 sig) 1)
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hS : HasCompactSupport F) :
    Tendsto (D (unitaryWeightedLieOrbital μ F)) (𝓝[unitaryLieRegularAngles] (0 : Angles))
      (𝓝 (unitaryRankOneCollisionLimit F)) := by
  let f : ℝ × ℂ → ℂ := F ∘ unitaryRankOneTestMap
  have hf : ContDiff ℝ ∞ f := by
    let T : (ℝ × ℂ) →L[ℝ] A := unitaryRankOneTestMap.toContinuousLinearMap
    exact hF.comp T.contDiff
  have hfs : HasCompactSupport f := hS.comp_isClosedEmbedding
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr unitaryRankOneTestMap_injective))
  obtain ⟨K, hK⟩ := (hfs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hLip : LipschitzWith ⟨max K 0, le_max_right _ _⟩ f := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun x => ?_
    exact (hK x).trans (le_max_left _ _)
  obtain ⟨K', hK'⟩ := hfs.isBounded.exists_norm_le
  let R := max K' 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hcut (x : ℝ × ℂ) (hx : R < |x.1|) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have h₁ : |x.1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le x
    exact hx.not_ge (h₁.trans ((hK' x hs).trans (le_max_left _ _)))
  let Φ := unitaryWeightedLieOrbital μ F
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) ^ 2 * (2 * Complex.I)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ?_))
      (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    positivity
  let d (t : ℝ) := c⁻¹ * D Φ (L t)
  have hd : ∀ᶠ t in 𝓝[≠] (0 : ℝ), HasDerivAt (unitaryRankOneWeightedElliptic f) (d t) t := by
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hΦ :=
      (contDiffAt_unitaryWeightedLieOrbital μ hF hS (rankOneCartanLine_regular ht)).differentiableAt
        (by simp)
    have hline : HasDerivAt (fun s => Φ (L s)) (D Φ (L t)) t := by
      rw [collisionDerivative_rankOne_zero]
      exact hΦ.hasFDerivAt.comp_hasDerivAt t (L : ℝ →ₗ[ℝ] Angles).toContinuousLinearMap.hasDerivAt
    apply (hline.const_mul (c⁻¹)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    change unitaryRankOneWeightedElliptic f s = c⁻¹ * unitaryWeightedLieOrbital μ F (L s)
    rw [weightedLieOrbital_rankOneCartanLine μ hμ hF.continuous hS hs, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]
  have hchamber (w : ι → Equiv.Perm (Fin 2)) :
      Tendsto (D Φ) (𝓝[unitaryLieAngleChamber w] 0) (𝓝 (unitaryLieChamberCollisionValue μ F w)) := by
    have h := tendsto_unitaryLieChamberCollisionValue μ hF hS w
    rwa [show (fun a b : ι => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ι)
      from Subsingleton.elim _ _] at h
  have hlineLimit {s : Set ℝ} {w : ι → Equiv.Perm (Fin 2)}
      (hs : ∀ t ∈ s, L t ∈ unitaryLieAngleChamber w) :
      Tendsto d (𝓝[s] (0 : ℝ)) (𝓝 (c⁻¹ * unitaryLieChamberCollisionValue μ F w)) := by
    have hl := (hchamber w).comp (tendsto_rankOneCartanLine_chamber hs)
    change Tendsto (fun t => D Φ (L t)) _ _ at hl
    exact tendsto_const_nhds.mul hl
  have hLeft := hlineLimit (s := Iio 0) (fun _ ht => rankOneCartanLine_neg_mem_chamber ht)
  have hRight := hlineLimit (s := Ioi 0) (fun _ ht => rankOneCartanLine_pos_mem_chamber ht)
  have h := tendsto_unitaryRankOneWeightedElliptic_derivatives hLip hR hcut hd ⟨_, hLeft⟩ ⟨_, hRight⟩
  rw [← Iio_union_Ioi, nhdsWithin_union, tendsto_sup] at h
  have hval {a : ℂ} (ha : c⁻¹ * a = (-Real.pi : ℝ) • f (0, 0)) :
      a = unitaryRankOneCollisionLimit F := by
    calc
      a = c * (c⁻¹ * a) := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      _ = _ := by
        rw [ha]
        simp only [f, Function.comp_apply, ← Prod.zero_eq_mk, map_zero, c,
          unitaryRankOneCollisionLimit, Complex.real_smul, Complex.ofReal_neg]
        push_cast
        ring
  apply tendsto_unitaryLieRegularAngles_of_chambers
  intro w
  rcases rankOne_chamber_cases w with hw | hw
  · subst w
    rw [← hval (tendsto_nhds_unique hLeft h.1)]
    exact hchamber _
  · subst w
    rw [← hval (tendsto_nhds_unique hRight h.2)]
    exact hchamber _

end

end Langlands.RealReductive
