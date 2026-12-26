import Langlands.Endoscopy.Archimedean.InductionSections
import Langlands.Representation.RealReductive.InductionCartanUnitarity

/-! # Comparing Hilbert norms by averaging continuous sections -/

noncomputable section
open Langlands.RealReductive MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe u w w' d

namespace Induction

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}

theorem embed_injective : Function.Injective (embed P σ ν) := by
  intro F D h
  have he : onCompact F = onCompact D :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar (congrArg Subtype.val h)
  apply Subtype.ext
  funext x
  obtain ⟨k, s, rfl⟩ := P.exists_compact_mul_inducing x
  rw [F.property.2, D.property.2]
  exact congrArg (P.inducingRep σ ν s⁻¹) (DFunLike.congr_fun he k)

theorem denseRange_embed : DenseRange (embed P σ ν) := by
  intro x
  refine closure_mono ?_ (P.denseRange_normalizedInductionEmbed σ ν x)
  rintro _ ⟨F, rfl⟩
  exact ⟨⟨F.val, ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.2,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.2⟩, rfl⟩

theorem embed_translate (g : G) (F : sections P σ ν) :
    embed P σ ν (translate g F) = P.normalizedInductionRep σ ν g (embed P σ ν F) := by
  change P.compactPictureVector ν (onCompact_covariant (translate g F)) =
    P.normalizedInductionRep σ ν g (P.compactPictureVector ν (onCompact_covariant F))
  rw [ParabolicPair.normalizedInductionRep_compactPictureVector]
  refine ParabolicPair.compactPictureVector_congr ?_ _ _
  ext k
  change F.val (g⁻¹ * k) = P.compactExtension σ ν (onCompact F) (g⁻¹ * k)
  obtain ⟨b, s, hs⟩ := P.exists_compact_mul_inducing (g⁻¹ * k)
  rw [ParabolicPair.compactExtension_eq (onCompact_covariant F) hs, ← hs, F.property.2]
  rfl

theorem norm_embed_sq (F : sections P σ ν) :
    ‖embed P σ ν F‖ ^ 2 = ∫ k, ‖F.val k‖ ^ 2 ∂R.maximalCompactHaar := by
  let v := (embed P σ ν F : Lp σ.Space 2 R.maximalCompactHaar)
  change ‖v‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  have he : ⇑v =ᵐ[R.maximalCompactHaar] onCompact F :=
    ParabolicPair.coeFn_compactPictureVector (onCompact_covariant F)
  filter_upwards [he] with k hk
  rw [hk, ← norm_sq_eq_re_inner]
  rfl

theorem integral_left (hσ : σ.IsUnitary) (hν : ∀ Y, (ν Y).re = 0)
    (F : sections P σ ν) (g : G) :
    (∫ k, ‖F.val (g * k)‖ ^ 2 ∂R.maximalCompactHaar) = ‖embed P σ ν F‖ ^ 2 := by
  have h := norm_embed_sq (translate g⁻¹ F)
  rw [embed_translate] at h
  have he : ‖P.normalizedInductionRep σ ν g⁻¹ (embed P σ ν F)‖ = ‖embed P σ ν F‖ :=
    (P.normalizedInductionIsometryEquiv σ ν hσ hν g⁻¹).norm_map _
  rw [he] at h
  simpa only [translate, inv_inv] using h.symm

/-- The square of the scalar from the inducing action on the right.
Only the integral identity below uses the chosen factorization. -/
private def weight (P : ParabolicPair R) (g : G) : ℝ :=
  Real.exp (P.rho (P.splitCoord (P.inducingLevi (P.inducingPart g)⁻¹))) ^ 2

private theorem integral_right (hσ : σ.IsUnitary) (hν : ∀ Y, (ν Y).re = 0)
    (F : sections P σ ν) (g : G) :
    (∫ k, ‖F.val (k * g)‖ ^ 2 ∂R.maximalCompactHaar) = weight P g * ‖embed P σ ν F‖ ^ 2 := by
  have := R.isInvInvariant_maximalCompactHaar
  let b := P.compactPart g
  let s := P.inducingPart g
  have hs : (b : G) * s = g := P.compactPart_mul_inducingPart g
  calc
    _ = ∫ k : R.maximalCompact, weight P g * ‖F.val (k * b : R.maximalCompact)‖ ^ 2
        ∂R.maximalCompactHaar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      dsimp only
      have he : (k : G) * g = ((k * b : R.maximalCompact) : G) * (s : G) := by
        rw [Subgroup.coe_mul, mul_assoc, hs]
      rw [he, F.property.2, P.norm_inducingRep_apply hσ hν, mul_pow]
      rfl
    _ = _ := by
      rw [integral_const_mul, integral_mul_right_eq_self (μ := R.maximalCompactHaar)
        (fun k : R.maximalCompact => ‖F.val k‖ ^ 2) b, norm_embed_sq]

variable {Q : ParabolicPair R} {τ : HilbertRepresentation.{u,w'} Q.zeroLeviSubgroup}
  {η : Q.ComplexDual}

private theorem norm_comparison_sq (hσ : σ.IsUnitary) (hν : ∀ Y, (ν Y).re = 0)
    (hτ : τ.IsUnitary) (hη : ∀ Y, (η Y).re = 0) (θ : G ≃* G) (hθ : Continuous θ)
    (F : sections P σ ν) (D : sections Q τ η) (he : ∀ x, ‖D.val (θ x)‖ = ‖F.val x‖) :
    ‖embed Q τ η D‖ ^ 2 = (∫ k, weight P (θ.symm k) ∂R.maximalCompactHaar) *
      ‖embed P σ ν F‖ ^ 2 := by
  let f (l k : R.maximalCompact) := ‖D.val (θ l * k)‖ ^ 2
  have hc : Continuous (Function.uncurry f) :=
    (D.property.1.comp ((hθ.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))).norm.pow 2
  have hi : Integrable (Function.uncurry f)
      (R.maximalCompactHaar.prod R.maximalCompactHaar) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ l, ∫ k, f l k ∂R.maximalCompactHaar ∂R.maximalCompactHaar := by
      have h (l : R.maximalCompact) :
          (∫ k, f l k ∂R.maximalCompactHaar) = ‖embed Q τ η D‖ ^ 2 :=
        integral_left hτ hη D (θ l)
      simp_rw [h]
      simp
    _ = ∫ k, ∫ l, f l k ∂R.maximalCompactHaar ∂R.maximalCompactHaar := integral_integral_swap hi
    _ = _ := by
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      dsimp only
      rw [← integral_right hσ hν F (θ.symm k)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
      dsimp only
      rw [← he, map_mul, θ.apply_symm_apply]

/-- The factor is positive even when the matching families consist only of zero sections. -/
theorem norm_comparison (hσ : σ.IsUnitary) (hν : ∀ Y, (ν Y).re = 0)
    (hτ : τ.IsUnitary) (hη : ∀ Y, (η Y).re = 0) (θ : G ≃* G) (hθ : Continuous θ)
    (hi : Continuous θ.symm) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : sections P σ ν) (D : sections Q τ η),
      (∀ x, ‖D.val (θ x)‖ = ‖F.val x‖) → ‖embed Q τ η D‖ = c * ‖embed P σ ν F‖ := by
  let a := ∫ k, weight P (θ.symm k) ∂R.maximalCompactHaar
  by_cases ha : 0 < a
  · refine ⟨Real.sqrt a, Real.sqrt_pos.mpr ha, fun F D he => ?_⟩
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt ha.le]
    exact norm_comparison_sq hσ hν hτ hη θ hθ F D he
  · refine ⟨1, one_pos, fun F D he => ?_⟩
    have hD : ‖embed Q τ η D‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      rw [norm_comparison_sq hσ hν hτ hη θ hθ F D he]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha) (sq_nonneg _)
    have hF := norm_comparison_sq hτ hη hσ hν θ.symm hi D F (fun x => by
      rw [← he, θ.apply_symm_apply])
    rw [hD, mul_zero] at hF
    rw [sq_eq_zero_iff.mp hD, sq_eq_zero_iff.mp hF, mul_zero]

end Induction

open Langlands.Endoscopy.Archimedean.Induction in
theorem inductionSections : InductionSectionsStatement.{u,w,w',d} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ ν
  exact ⟨embed_injective, denseRange_embed, embed_translate,
    fun hσ hν _ _ _ hτ hη => norm_comparison hσ hν hτ hη⟩

end Langlands.Endoscopy.Archimedean
