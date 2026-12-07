import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformSmooth

/-!
# Invariance properties of the Levi product transform

For skew-Hermitian words, the value `Q f(g)` of the Levi product transform only depends on the
restriction of `R(g) f` to the compact block Levi `K_M`. Consequently `Q f` is left invariant under
the unipotent radical of the standard upper block parabolic whenever `f` is. For finite measures,
`Q` commutes with iterated right derivatives and preserves `K`-finiteness. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator Topology
open MeasureTheory Filter

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)]

section Transform

variable (B : BlockShape N) {r : Fin B.length → ℕ}
  (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
  (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))

/-- For skew-Hermitian words, `Q f₁(g₁) = Q f₂(g₂)` as soon as `R(g₁) f₁` and `R(g₂) f₂` agree on
the compact block Levi. -/
theorem leviDistributionTransform_congr_compactLevi
    (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    {f₁ f₂ : Langlands.GeneralLinear N F → ℂ} (hf₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₁)
    (hf₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f₂) {g₁ g₂ : Langlands.GeneralLinear N F}
    (h : Set.EqOn (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g₁ f₁)
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g₂ f₂) (compactLevi F B)) :
    leviDistributionTransform B D c ν f₁ g₁ = leviDistributionTransform B D c ν f₂ g₂ := by
  simp only [leviDistributionTransform]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have hs₁ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g₁ f₁) :=
    hf₁.comp contMDiff_mul_right
  have hs₂ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g₂ f₂) :=
    hf₂.comp contMDiff_mul_right
  exact iteratedRightDerivative_eqOn_compactLevi B hs₁ hs₂ h _
    (mem_compactLeviDirections_of_mem_leviWord B fun i => hD i (j i))
    (leviEmbedding_mem_compactLevi B k)

/-- For skew-Hermitian words, the Levi product transform of a smooth function that is left
invariant under the block unipotent radical `U` is again left invariant under `U`. -/
theorem leviDistributionTransform_unipotent_mul (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g, f (u * g) = f g)
    {u : Langlands.GeneralLinear N F} (hu : u ∈ B.unipotentSubgroup F)
    (g : Langlands.GeneralLinear N F) :
    leviDistributionTransform B D c ν f (u * g) = leviDistributionTransform B D c ν f g := by
  apply leviDistributionTransform_congr_compactLevi B D c ν hD hf hf
  rintro _ ⟨k, rfl⟩
  change f (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * (u * g)) =
    f (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * g)
  have h1 : B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * (u * g) =
      (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * u *
        (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)))⁻¹) *
      (B.leviEmbedding F (fun i => (k i : Langlands.GeneralLinear (B.size i) F)) * g) := by
    group
  rw [h1, hU _ (B.levi_conj_mem_unipotentSubgroup F _ hu)]

variable [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

/-- For finite measures, the Levi product transform commutes with iterated right derivatives of
smooth functions. -/
theorem iteratedRightDerivative_leviDistributionTransform (hν : ∀ i j, IsFiniteMeasure (ν i j))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) :
    ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      iteratedRightDerivative F Xs (leviDistributionTransform B D c ν f) =
        leviDistributionTransform B D c ν (iteratedRightDerivative F Xs f)
  | [] => rfl
  | X :: Xs => by
    change rightDerivative (matrixModel F N) X
        (iteratedRightDerivative F Xs (leviDistributionTransform B D c ν f)) =
      leviDistributionTransform B D c ν
        (rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs f))
    rw [iteratedRightDerivative_leviDistributionTransform hν hf Xs]
    exact (leviDistributionTransform_smooth B D c ν hν
      (contMDiff_iteratedRightDerivative hf Xs)).2 X

/-- For finite measures, the Levi product transform of a smooth `K`-finite function is
`K`-finite. -/
theorem leviDistributionTransform_mem_kFiniteVectors (hν : ∀ i j, IsFiniteMeasure (ν i j))
    {f : Langlands.GeneralLinear N F → ℂ} (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hfin : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N)) :
    leviDistributionTransform B D c ν f ∈
      kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
        (unitaryCompact F N) := by
  rw [mem_kFiniteVectors_iff] at hfin ⊢
  let R := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F)
  let V := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    R (k : Langlands.GeneralLinear N F) f)
  have hVs : ∀ v ∈ V, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hf.comp contMDiff_mul_right
    | zero => exact contMDiff_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul a x _ hx => exact smooth_const_mul a hx
  let Qlin : V →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ) :=
    { toFun := fun v => leviDistributionTransform B D c ν v.val
      map_add' := fun v w => leviDistributionTransform_add B D c ν hν (hVs v v.2) (hVs w w.2)
      map_smul' := fun a v => leviDistributionTransform_smul B D c ν a (hVs v v.2) }
  have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      R (k : Langlands.GeneralLinear N F) (leviDistributionTransform B D c ν f)) ≤
      LinearMap.range Qlin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨R (k : Langlands.GeneralLinear N F) f, Submodule.subset_span ⟨k, rfl⟩⟩,
      leviDistributionTransform_rightTranslation B D c ν _ f⟩
  have : FiniteDimensional ℂ V := hfin
  exact Submodule.finiteDimensional_of_le hle

end Transform

end Langlands.NormalizedIntertwining.Archimedean
