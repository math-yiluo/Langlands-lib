import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonSphericalIntegral

/-!
# Unnormalized presentation from regularized segment-pair coefficients

Entire continuations of the scalar integrals of flat sections with the low
boundary factor give an unnormalized presentation with that denominator.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ} {B : BlockShape N}
  {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}

/-- In the single-inversion case, entire continuations of the boundary-regularized
intertwining integrals on flat sections yield an unnormalized presentation whose
denominator is the low boundary product. -/
def DiscreteSeriesSegmentPairContinuationFor (F : Type) [RCLike F] [MeasurableSpace F] : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    (μ : AdditiveHaarMeasure F) (i j : Fin B.length) (r s : ℕ) (D : ℂ → ℂ)
    (U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)),
    permutationInversions B.length σ = {(i, j)} →
    Differentiable ℂ D →
    (∀ z, 0 < z.re → D z ≠ 0) →
    IsUnnormalizedPresentation μ σ π U →
    (∀ l, IsAdmissibleGKModule ((permutedBlocks σ π) l).gkRep) →
    (∃ c : ℝ, ∀ (f : inducedKFinite π 0) (k : unitaryCompact F N)
        (m : (permutedShape B σ).Levi F),
      ∃ G : (Fin B.length → ℂ) → ℂ, Differentiable ℂ G ∧
        ∀ t, c < (t i - t j).re →
          G t = segmentPairRegularizer D r s (t i - t j) *
            ∫ y : InversionCoordinates B σ → F,
              (changeExponents B π 0 t f).val
                (inversionIntegralArgument σ y ((permutedShape B σ).leviEmbedding F m * k.val))
              ∂(Measure.pi fun _ => μ.measure)) →
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation μ σ π P ∧
      P.den = fun t => segmentPairRegularizer D r s (t i - t j)

private theorem differentiable_product {ι : Type*} [DecidableEq ι] (I : Finset ι)
    {g : ι → (Fin B.length → ℂ) → ℂ} (hg : ∀ l ∈ I, Differentiable ℂ (g l)) :
    Differentiable ℂ (fun t => ∏ l ∈ I, g l t) := by
  intro t
  exact (HasFDerivAt.finsetProd (g' := fun l => fderiv ℂ (g l) t)
    fun l hl => (hg l hl t).hasFDerivAt).differentiableAt

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
theorem discreteSeriesSegmentPairContinuation : DiscreteSeriesSegmentPairContinuationFor F := by
  classical
  intro N B σ π μ i j r s D U hσ hDd hD hU hadm hscalar
  obtain ⟨cU, hU⟩ := hU
  obtain ⟨cG, hscalar⟩ := hscalar
  let c : ℝ := max (max cU cG) (((r : ℝ) + (s : ℝ)) / 2)
  let C : Set (Fin B.length → ℂ) :=
    {t | ∀ ij ∈ permutationInversions B.length σ, c < (t ij.1 - t ij.2).re}
  let den (t : Fin B.length → ℂ) := segmentPairRegularizer D r s (t i - t j)
  let b (t : Fin B.length → ℂ) := den t / U.den t
  have hC := isOpen_inversionCone σ c
  have hCne := inversionCone_nonempty σ c
  have hgap (t : Fin B.length → ℂ) (ht : t ∈ C) : c < (t i - t j).re :=
    ht (i, j) (by simp [hσ])
  have hUon (t : Fin B.length → ℂ) (ht : t ∈ C) :=
    hU t (fun ij hij => ((le_max_left cU cG).trans (le_max_left _ _)).trans_lt (ht ij hij))
  have hden : Differentiable ℂ den := by
    change Differentiable ℂ (fun t : Fin B.length → ℂ => ∏ l ∈ Finset.range (min r s + 1),
      D (t i - t j - ((r : ℂ) + (s : ℂ)) / 2 + (l : ℂ)))
    apply differentiable_product
    intro l _
    exact hDd.comp ((((differentiable_apply i).sub (differentiable_apply j)).sub_const _).add_const _)
  have hdenOn (t : Fin B.length → ℂ) (ht : t ∈ C) : den t ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    apply hD
    have h := (le_max_right (max cU cG) _).trans_lt (hgap t ht)
    simpa only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
      using (by linarith [Nat.cast_nonneg (α := ℝ) l] :
        0 < (t i - t j).re - ((r : ℝ) + (s : ℝ)) / 2 + (l : ℝ))
  have hden₀ : ∃ t, den t ≠ 0 :=
    hCne.imp hdenOn
  have hθ (l : Fin (permutedShape B σ).length) :
      Differentiable ℂ (fun t => permutedParameter σ t l) := differentiable_apply (σ⁻¹ l)
  have hcoef : U.HasEntireCompactContinuationOn C b := by
    intro f k m
    obtain ⟨G, hGd, hG⟩ := hscalar f k m
    let γ (t : Fin B.length → ℂ) := (inducingCharacter (permutedShape B σ) (permutedParameter σ t) m)⁻¹
    have hγ : Differentiable ℂ γ := by
      apply Differentiable.inv
      · unfold inducingCharacter
        apply differentiable_product
        intro l _
        exact ((hθ l).add_const _).const_cpow
          (.inl (by exact_mod_cast Units.ne_zero (normalizedDeterminantAbs F _ (m l))))
      · exact fun t => PrincipalSeries.inducingCharacter_ne_zero _ _
    refine ⟨fun t => γ t * G t, hγ.mul hGd, fun t ht => ?_⟩
    let ft := changeExponents B π 0 t f
    let g := (permutedShape B σ).leviEmbedding F m * k.val
    have h := congrFun (congrFun (U.compactRestriction_value t ft) k) m
    change γ t * ((U.value t).1 ft).val g =
      (U.den t)⁻¹ * U.chartNumerator t (compactRestriction ft) k m at h
    have hft : compactRestriction ft = compactRestriction f :=
      compactRestriction_changeExponents B π 0 t f
    rw [hft] at h
    have hint := ((hUon t ht).2 ft g).2
    change γ t * G t = _
    rw [hG t (((le_max_right cU cG).trans (le_max_left _ _)).trans_lt (hgap t ht))]
    change γ t * (den t * ∫ y : InversionCoordinates B σ → F,
      ft.val ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ y * g)
        ∂(Measure.pi fun _ => μ.measure)) = _
    rw [hint]
    calc
      _ = den t * (γ t * ((U.value t).1 ft).val g) := mul_left_comm _ _ _
      _ = den t * ((U.den t)⁻¹ * U.chartNumerator t (compactRestriction f) k m) :=
        congrArg (fun z : ℂ => den t * z) h
      _ = _ := by simp only [b, div_eq_mul_inv, mul_assoc]
  obtain ⟨P, hPden, hPnum⟩ :=
    U.exists_of_compactChartContinuation hθ hadm hC hCne hden hden₀ b hcoef
  refine ⟨P, ⟨c, fun t ht => ?_⟩, hPden⟩
  have htd := hdenOn t ht
  have htU := hUon t ht
  refine ⟨by simpa only [MeromorphicFamily.IsRegularAt, hPden] using htd, ?_⟩
  have hvalue : P.value t = U.value t := by
    rw [MeromorphicFamily.value, MeromorphicFamily.value, hPden, hPnum t ht, smul_smul]
    simp only [b, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ htd, one_mul]
  rw [hvalue]
  exact htU.2

end Langlands.NormalizedIntertwining.Archimedean
