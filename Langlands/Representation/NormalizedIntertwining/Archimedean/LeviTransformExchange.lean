import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviWordReorder
import Langlands.Geometry.Manifold.LinearLieGroup.Basic

/-!
# The Levi product transform under the intertwining integral

Let `Q = leviDistributionTransform B D c ν` be the Levi product transform of the module
`InducedDistributionQuotient`, built from finite measures and skew-Hermitian words. For a smooth
function `f` on `GL_N(F)` with smooth intertwining integral `T f(h) = ∫_x f(w_σ⁻¹ n(x) h) dx`,
whose block Levi majorants have integrable intertwining integrands, the function
`x ↦ Q f(w_σ⁻¹ n(x) g)` is integrable and its integral is the Levi product transform of `σB`, for
the permuted data, applied to `T f` at `g`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- The letters of the block Levi word of skew-Hermitian block words are directions of `K_M`. -/
theorem mem_compactLeviDirections_of_mem_leviWord (B : BlockShape N)
    {Dw : ∀ i : Fin B.length, List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
    (hD : ∀ i, ∀ Y ∈ Dw i, Y.conjTranspose = -Y) :
    ∀ X ∈ leviWord B Dw, X ∈ compactLeviDirections B := by
  intro X hX
  obtain ⟨i, -, hXi⟩ := List.mem_flatMap.mp hX
  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hXi
  exact ⟨i, Y, hD i Y hY, rfl⟩

theorem leviEmbedding_mem_compactLevi (B : BlockShape N)
    (k : ∀ i, unitaryCompact F (B.size i)) :
    B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) ∈
      compactLevi F B :=
  ⟨k, rfl⟩

theorem continuous_leviEmbedding_unitaryCompact (B : BlockShape N) :
    Continuous fun k : (∀ i, unitaryCompact F (B.size i)) =>
      B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) :=
  (B.leviEmbeddingContinuous F).continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

/-- The compact groups `K_n` are second countable. -/
theorem secondCountableTopology_unitaryCompact (n : ℕ) :
    SecondCountableTopology (unitaryCompact F n) :=
  Langlands.LinearLieGroup.secondCountableTopology_subgroup (unitaryCompact F n)

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
  [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

/-- The Levi product transform under the intertwining integral. Let `Q` be the Levi product
transform of finite measures `ν` and skew-Hermitian words `D`, and `f` smooth with smooth
intertwining integral `T f(h) = ∫_x f(w⁻¹ n(x) h) dx`. Suppose that the block Levi majorants of `f`
along words of length at most `L` in the directions of `K_M` have integrable intertwining
integrands, and that the block Levi words of `D` have length at most `L`. Then
`x ↦ Q f(w⁻¹ n(x) g)` is integrable, and its integral is the Levi product transform of `σB` for
the data `i ↦ (D, c, ν)(σ⁻¹ i)`, applied to `T f` at `g`. -/
theorem leviDistributionTransform_intertwining (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) {r : Fin B.length → ℕ}
    (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
    (hν : ∀ i j, IsFiniteMeasure (ν i j)) (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hT : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun h => ∫ x,
      f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h) ∂(Measure.pi fun _ => μ)))
    {L : ℕ} (hL : ∀ j : (∀ i, Fin (r i)), (leviWord B fun i => D i (j i)).length ≤ L)
    (hint : ∀ D' : List (Matrix (Fin N) (Fin N) F),
      (∀ X ∈ D', X ∈ compactLeviDirections B) → D'.length ≤ L → ∀ g,
        Integrable (fun x => leviSupMajorant F B D' f
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ))
    (g : Langlands.GeneralLinear N F) :
    Integrable (fun x => leviDistributionTransform B D c ν f
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
        (Measure.pi fun _ => μ) ∧
      ∫ x, leviDistributionTransform B D c ν f
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g)
          ∂(Measure.pi fun _ => μ) =
        leviDistributionTransform (permutedShape B σ) (r := fun i => r (σ⁻¹ i))
          (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
          (fun h => ∫ x, f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
            ∂(Measure.pi fun _ => μ)) g := by
  classical
  have := hν
  have := fun n => secondCountableTopology_unitaryCompact (F := F) n
  have hex := integral_iteratedRightDerivative_rightTranslation μ B σ hf hT hint
  have hTg : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g (fun h => ∫ x,
        f ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
          ∂(Measure.pi fun _ => μ))) :=
    hT.comp contMDiff_mul_right
  have hreorder := fun j : (∀ i, Fin (r i)) =>
    iteratedRightDerivative_map_leviWord B σ (fun i => D i (j i)) hTg
  set w := weylRepresentative F B σ with hw
  set P := Measure.pi fun _ : InversionCoordinates B σ => μ with hP
  set T : Langlands.GeneralLinear N F → ℂ :=
    fun h => ∫ x, f (w⁻¹ * inversionRadical F B σ x * h) ∂P with hTdef
  have hcn : Continuous fun x : InversionCoordinates B σ → F =>
      w⁻¹ * inversionRadical F B σ x * g :=
    (continuous_const.mul (continuous_inversionRadical B σ)).mul continuous_const
  -- the integrand of the index `j`
  set Φ : (∀ i, Fin (r i)) →
      (InversionCoordinates B σ → F) × (∀ i, unitaryCompact F (B.size i)) → ℂ :=
    fun j z => iteratedRightDerivative F (leviWord B fun i => D i (j i))
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
        (w⁻¹ * inversionRadical F B σ z.1 * g) f)
      (B.leviEmbedding F fun i => (z.2 i : Langlands.GeneralLinear (B.size i) F)) with hΦ
  have hΦc : ∀ j, Continuous (Φ j) := fun j =>
    (continuous_iteratedRightDerivative_rightTranslation hf _).comp
      ((hcn.comp continuous_fst).prodMk
        ((continuous_leviEmbedding_unitaryCompact B).comp continuous_snd))
  have hDj : ∀ j : (∀ i, Fin (r i)),
      ∀ X ∈ leviWord B (fun i => D i (j i)), X ∈ compactLeviDirections B :=
    fun j => mem_compactLeviDirections_of_mem_leviWord B fun i => hD i (j i)
  have hΦi : ∀ j, Integrable (Φ j) (P.prod (Measure.pi fun i => ν i (j i))) := by
    intro j
    refine Integrable.mono' ((hint _ (hDj j) (hL j) g).comp_fst _)
      (hΦc j).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    exact norm_le_leviSupMajorant B _ hf _ (leviEmbedding_mem_compactLevi B z.2)
  have hLHS : (fun x => leviDistributionTransform B D c ν f
      (w⁻¹ * inversionRadical F B σ x * g)) = fun x => ∑ j : (∀ i, Fin (r i)),
        (∏ i, c i (j i)) * ∫ k, Φ j (x, k) ∂(Measure.pi fun i => ν i (j i)) := rfl
  have hintj : ∀ j : (∀ i, Fin (r i)), Integrable (fun x => (∏ i, c i (j i)) *
      ∫ k, Φ j (x, k) ∂(Measure.pi fun i => ν i (j i))) P :=
    fun j => (hΦi j).integral_prod_left.const_mul _
  refine ⟨?_, ?_⟩
  · rw [hLHS]
    exact integrable_finsetSum _ fun j _ => hintj j
  rw [hLHS, integral_finsetSum _ fun j _ => hintj j]
  have hword : ∀ j : (∀ i, Fin (r i)),
      ∫ x, (∏ i, c i (j i)) * ∫ k, Φ j (x, k) ∂(Measure.pi fun i => ν i (j i)) ∂P =
        (∏ i, c i (j i)) * ∫ k', iteratedRightDerivative F
          (leviWord (permutedShape B σ) fun i => D (σ⁻¹ i) (j (σ⁻¹ i)))
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g T)
          ((permutedShape B σ).leviEmbedding F fun i =>
            (k' i : Langlands.GeneralLinear (B.size (σ⁻¹ i)) F))
          ∂(Measure.pi fun i => ν (σ⁻¹ i) (j (σ⁻¹ i))) := by
    intro j
    rw [integral_const_mul]
    congr 1
    rw [integral_integral_swap (f := fun x k => Φ j (x, k)) (hΦi j)]
    have hk : ∀ k : (∀ i, unitaryCompact F (B.size i)), ∫ x, Φ j (x, k) ∂P =
        iteratedRightDerivative F
          (leviWord (permutedShape B σ) fun i => D (σ⁻¹ i) (j (σ⁻¹ i)))
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g T)
          ((permutedShape B σ).leviEmbedding F fun i =>
            (k (σ⁻¹ i) : Langlands.GeneralLinear (B.size (σ⁻¹ i)) F)) := by
      intro k
      have h1 := hex _ (hDj j) (hL j) g (leviEmbedding_mem_compactLevi B k)
      rw [hreorder j, weylRepresentative_conj_leviEmbedding] at h1
      exact h1
    simp only [hk]
    have hmp := (measurePreserving_piCongrLeft (fun i => ν i (j i)) σ⁻¹).integral_comp'
      (fun k : (∀ i, unitaryCompact F (B.size i)) => iteratedRightDerivative F
          (leviWord (permutedShape B σ) fun i => D (σ⁻¹ i) (j (σ⁻¹ i)))
          (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g T)
          ((permutedShape B σ).leviEmbedding F fun i =>
            (k (σ⁻¹ i) : Langlands.GeneralLinear (B.size (σ⁻¹ i)) F)))
    rw [← hmp]
    congr 1
    funext k'
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [Finset.sum_congr rfl fun j _ => hword j]
  exact Fintype.sum_equiv (Equiv.piCongrLeft' (fun i => Fin (r i)) σ) _ _ fun j => by
    rw [← Equiv.prod_comp σ⁻¹ (fun i => c i (j i))]
    rfl

end Langlands.NormalizedIntertwining.Archimedean
