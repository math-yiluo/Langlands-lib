import Langlands.Endoscopy.Weighted.TwistedRootRestriction
import Langlands.Endoscopy.Weighted.RootCoefficientInductionProof
import Langlands.Endoscopy.Weighted.BasisRestrictionProof
import Langlands.Endoscopy.Weighted.UnitSpecializationProof

/-! # Restriction of twisted root coefficients through the centralizer -/

set_option autoImplicit false

open Classical Filter Topology
open scoped RealInnerProductSpace
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm BasisRestriction GMFamily
universe t e f g u

/-- Summing over two successive fibers carries a linear map through the inner sum. -/
private theorem rootSum_map_rootSum {B A C : Type} [Fintype B] [Fintype A] (p : B → A) (r : A → C)
    {V : Type g} [AddCommGroup V] [Module ℝ V] {E : Type e} [AddCommGroup E] [Module ℝ E]
    (ν : V →ₗ[ℝ] E) (ρ : B → V) :
    rootSum r (ν ∘ rootSum p ρ) = rootSum (r ∘ p) (ν ∘ ρ) := by
  funext j
  simp only [rootSum, Function.comp_apply, map_sum]
  refine (Finset.sum_fiberwise_eq_sum_filter Finset.univ
    (Finset.univ.filter fun a => r a = j) p (ν ∘ ρ)).trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]

/-- The two routes from an ordinary root to the final twisted center give
identical sums. A zero projection needs no ordinary root expansion. -/
private theorem twistedVectors
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) {Ω Ω' : Type} [Fintype Ω]
    (q : Ω → Ω') (x : Ω → E) (y : Ω' → E) (c : Ω → ℝ) (d : Ω' → ℝ)
    (hx : ∀ i, U.starProjection (x i) = y (q i))
    (h : CentralizerRootData.{t,e,f,g} F U q x y c d) (j : Ω') :
    d j • y j = ∑ i with q i = j, U.starProjection (c i • x i) := by
  by_cases hz : y j = 0
  · rw [hz, smul_zero]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [map_smul, hx, (Finset.mem_filter.mp hi).2, hz, smul_zero]
  obtain ⟨B, A, K, J, _, _, _, _, D, T, p, s, r, W, _, _, V, _, _, π, μ, ν, Y, ρ, X, σ,
    hq, hπ, _, _, hp, hi, hρ, hσ, hpole, hc, hd⟩ := h
  have he := (rootCoefficientInduction.{t,g,f} D T p hp hi).2 (F := F) π Y ρ X σ hρ hσ hpole
  have hs : r ∘ p = q ∘ s := funext fun b => (hq b).symm
  have hv : ν ∘ (π ∘ ρ) = U.starProjection.toLinearMap ∘ (μ ∘ ρ) :=
    funext fun b => (hπ (ρ b)).symm
  -- Flatten along r ∘ p, then regroup along q ∘ s.
  rw [hd j hz, he, rootSum_map_rootSum, hs, hv, ← rootSum_map_rootSum]
  unfold rootSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc i (by rwa [(Finset.mem_filter.mp hi).2])]
  rfl

/-- Local constancy of a single logarithmic weight off its singular set. -/
private theorem weight_near
    {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Ω I : Type} [Fintype I] (χ : Ω → I → ℤ) (c : Ω → ℝ) (a₀ : Torus F I) (i : Ω)
    (h : eval (χ i) a₀ ≠ (eval (χ i) a₀)⁻¹) :
    ∀ᶠ a in 𝓝 a₀, weight χ c a i = weight χ c a₀ i := by
  have hn : ((eval (χ i) a₀ : F) - (eval (χ i) a₀ : F)⁻¹) ≠ 0 := by
    intro h0
    apply h
    ext
    rw [Units.val_inv_eq_inv_val]
    exact sub_eq_zero.mp h0
  have ht : Continuous fun a : Torus F I => (eval (χ i) a : F) - (eval (χ i) a : F)⁻¹ := by
    simp_rw [← Units.val_inv_eq_inv_val]
    exact (Units.continuous_val.comp (continuous_eval _)).sub
      (Units.continuous_val.comp (continuous_eval _).inv)
  filter_upwards [ht.continuousAt.eventually (residueNormalizedAbsoluteValue_eventually_eq hn)]
    with a ha
  simp only [weight, monomial, ha]

/-- A projected moment only sees the weights at nonzero vectors. Intersect their
neighborhoods before comparing the products in the finite sum. -/
private theorem moment_near {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type} [Fintype Ω] {Z : Type t} [TopologicalSpace Z]
    (n : ℕ) (v : Ω → E) (w : Z → Ω → ℂ) (a₀ : Z)
    (hw : ∀ i, v i ≠ 0 → ∀ᶠ a in 𝓝 a₀, w a i = w a₀ i) :
    ∀ᶠ a in 𝓝 a₀, moment n v (w a) = moment n v (w a₀) := by
  filter_upwards [eventually_all.mpr fun i : {i // v i ≠ 0} => hw i.val i.prop] with a ha
  unfold moment
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : gramVolume (v ∘ l) = 0
  · simp [hl]
  · have hi := (gramVolume_ne_zero_iff _).mp hl
    exact congrArg ((gramVolume (v ∘ l) : ℂ) * ·)
      (Finset.prod_congr rfl fun k _ => ha ⟨l k, hi.ne_zero k⟩)

/-- Projected induction at each twisted root and local specialization of the
signed coefficient to the intermediate center. -/
theorem twistedRootRestriction :
    TwistedRootRestrictionStatement.{t,e,f,g,u} := by
  intro F _ _ _ _ _ ι _ _ _ E _ _ _ D L Ω Ω' _ _ q x y c d hx h
  have hv := twistedVectors _ q x y c d hx h
  refine ⟨hv, ?_⟩
  intro R hL hflat I K _ _ χ ψ a₀ b he hb
  have hbase := restriction ι E D L R hL Ω Ω' q x y c d hflat hx hv I K χ ψ F a₀ b he
  have hnear := moment_near (degree D L R) (y ∘ q) (weight χ c) a₀ fun i hi =>
    weight_near χ c a₀ i (by rw [he i hi]; exact hb i hi)
  filter_upwards [hnear] with a ha
  have hproj := projection ι E D L R hL Ω x hflat
  rw [← hbase, hproj, hproj,
    show (fun i => (D.relative L)ᗮ.starProjection (x i)) = y ∘ q from funext hx]
  exact ha

end Langlands.Endoscopy.Weighted.Unramified
