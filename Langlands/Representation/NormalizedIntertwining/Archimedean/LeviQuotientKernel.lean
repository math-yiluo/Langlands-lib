import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding

/-!
# The kernel of a Levi quotient under transferred numerators

Let `Q` be a Levi quotient from singleton character blocks `π̃` onto blocks `π` of a shape `B`,
`Q'` the Levi product transform of the permuted data, and `P̃` a presentation of `M(σ̃, π̃, ·)`
for the refinement `σ̃` of a permutation `σ` of the blocks. If the majorants of iterated compact
derivatives have integrable intertwining integrals on a cone, then at every parameter `s` the
composite `Q' ∘ num(s̃)` vanishes on the kernel of `Q` on `I(π̃, s̃)_K`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}
  [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]

/-- Evaluation at `g` of a Levi product transform of finite measures, as a linear functional on
the `K`-finite functions of a block induction. -/
def leviEvaluation (B' : BlockShape N) {r' : Fin B'.length → ℕ}
    (D' : ∀ i, Fin (r' i) → List (Matrix (Fin (B'.size i)) (Fin (B'.size i)) F))
    (c' : ∀ i, Fin (r' i) → ℂ) (ν' : ∀ i, Fin (r' i) → Measure (unitaryCompact F (B'.size i)))
    (hν' : ∀ i j, IsFiniteMeasure (ν' i j)) {B'' : BlockShape N} (π'' : Blocks F B'')
    (u : Fin B''.length → ℂ) (g : Langlands.GeneralLinear N F) :
    inducedKFinite π'' u →ₗ[ℂ] ℂ where
  toFun G := leviDistributionTransform B' D' c' ν' G g
  map_add' G₁ G₂ := by
    rw [Submodule.coe_add, leviDistributionTransform_add B' D' c' ν' hν'
      (smooth_of_mem_inducedKFinite G₁) (smooth_of_mem_inducedKFinite G₂)]
    rfl
  map_smul' a G := by
    rw [Submodule.coe_smul, leviDistributionTransform_smul B' D' c' ν' a
      (smooth_of_mem_inducedKFinite G)]
    rfl

variable [MeasurableSpace F] [BorelSpace F]

/-- The kernel of a Levi quotient is annihilated by the permuted Levi transform of the numerators
of a presentation of the refined intertwining operator. -/
theorem leviQuotient_kernel (μ : AdditiveHaarMeasure F) (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) {π : Blocks F B} {πt : Blocks F (singletons N)}
    {r : Fin B.length → ℕ} {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
    {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}
    (hQ : IsLeviQuotient B π πt D c ν)
    (χt : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχtmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space)
    (χt' : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ)
    (hχt' : ∀ p (v : ((permutedBlocks (singletonPermutation B σ) πt :
      Blocks F (singletons N)) p).KFinite) g, v.val g = (χt' p g : ℂ) * v.val 1)
    (hχt'mem : ∀ p, (fun x => (χt' p x : ℂ)) ∈
      ((permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) p).space)
    (P : MeromorphicFamily πt (permutedBlocks (singletonPermutation B σ) πt) id
      (permutedParameter (singletonPermutation B σ)))
    (hP : IsUnnormalizedPresentation μ (singletonPermutation B σ) πt P)
    (hmaj : ∀ L : ℕ, ∃ c₁ : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c₁ < (s ij.1).re - (s ij.2).re) →
      ∀ {f : Langlands.GeneralLinear N F → ℂ}, f ∈ inducedKFinite πt (singletonParameter B s) →
      ∀ D' : List (Matrix (Fin N) (Fin N) F), (∀ X ∈ D', X ∈ compactLeviDirections B) →
      D'.length ≤ L → ∀ g : Langlands.GeneralLinear N F,
        Integrable (fun x : InversionCoordinates B σ → F =>
            leviSupMajorant F B D' f
              ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
          (Measure.pi fun _ => μ.measure))
    (s : Fin B.length → ℂ) (f : inducedKFinite πt (singletonParameter B s))
    (hf : leviDistributionTransform B D c ν f = 0) :
    leviDistributionTransform (permutedShape B σ) (r := fun i => r (σ⁻¹ i))
        (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
        ((P.num (singletonParameter B s)).1 f : Langlands.GeneralLinear N F → ℂ) = 0 := by
  classical
  have hν' : ∀ i j, IsFiniteMeasure ((fun i => ν (σ⁻¹ i)) i j) := fun i j => hQ.finite _ _
  have hD' : ∀ i j, ∀ X ∈ (fun i => D (σ⁻¹ i)) i j, X.conjTranspose = -X :=
    fun i j => hQ.skew _ _
  let L := Finset.univ.sup fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length
  have hL : ∀ j : (∀ i, Fin (r i)), (leviWord B fun i => D i (j i)).length ≤ L :=
    fun j => Finset.le_sup (f := fun j : (∀ i, Fin (r i)) => (leviWord B fun i => D i (j i)).length)
      (Finset.mem_univ j)
  obtain ⟨c₁, hc₁⟩ := hmaj L
  obtain ⟨c₂, hc₂⟩ := hP
  -- The identity on the cone, from the exchange identity.
  have hcone : ∀ t : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, max c₁ c₂ < (t ij.1 - t ij.2).re) →
      ∀ f : inducedKFinite πt (singletonParameter B t), leviDistributionTransform B D c ν f = 0 →
      leviDistributionTransform (permutedShape B σ) (r := fun i => r (σ⁻¹ i))
        (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
        ((P.num (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) = 0 := by
    intro t ht f hf
    have ht₂ := singletonParameter_cone B σ (c := c₂)
      fun ij hij => (le_max_right _ _).trans_lt (ht ij hij)
    obtain ⟨hreg, hint⟩ := hc₂ _ ht₂
    have hT : (fun h => ∫ x, (f : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
          ∂(Measure.pi fun _ => μ.measure)) =
        ((P.value (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) := by
      funext h
      calc _ = ∫ y, (f : Langlands.GeneralLinear N F → ℂ)
            ((weylRepresentative F (singletons N) (singletonPermutation B σ))⁻¹ *
              inversionRadical F (singletons N) (singletonPermutation B σ) y * h)
              ∂(Measure.pi fun _ => μ.measure) := by
            rw [weylRepresentative_singletonPermutation B σ F]
            exact (integral_inversionRadical_singletonPermutation B σ F μ.measure
              (fun y => (f : Langlands.GeneralLinear N F → ℂ)
                ((weylRepresentative F B σ)⁻¹ * y * h))).symm
        _ = _ := (hint f h).2
    have hsm := smooth_of_mem_inducedKFinite f
    have hTsm : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ (fun h => ∫ x,
        (f : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * h)
          ∂(Measure.pi fun _ => μ.measure)) := by
      rw [hT]
      exact smooth_of_mem_inducedKFinite _
    have hint' : ∀ D' : List (Matrix (Fin N) (Fin N) F),
        (∀ X ∈ D', X ∈ compactLeviDirections B) → D'.length ≤ L → ∀ g,
          Integrable (fun x => leviSupMajorant F B D' f
            ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
            (Measure.pi fun _ => μ.measure) := by
      intro D' hD hDL g
      refine hc₁ t (fun ij hij => ?_) f.2 D' hD hDL g
      have := ht ij hij
      rw [Complex.sub_re] at this
      exact (le_max_left _ _).trans_lt this
    have hzero : ∀ g, leviDistributionTransform (permutedShape B σ) (r := fun i => r (σ⁻¹ i))
        (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
        ((P.value (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) g = 0 := by
      intro g
      have hex := (leviDistributionTransform_intertwining μ.measure B σ D c ν hQ.finite hQ.skew
        hsm hTsm hL hint' g).2
      rw [hf, hT] at hex
      simpa using hex.symm
    have hval : ((P.value (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) =
        (P.den (singletonParameter B t))⁻¹ •
          ((P.num (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) := rfl
    have hnum : ((P.num (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) =
        P.den (singletonParameter B t) •
          ((P.value (singletonParameter B t)).1 f : Langlands.GeneralLinear N F → ℂ) := by
      rw [hval, smul_smul, mul_inv_cancel₀ hreg, one_smul]
    rw [hnum, leviDistributionTransform_smul _ _ _ _ _ (smooth_of_mem_inducedKFinite _)]
    funext g
    rw [Pi.smul_apply, hzero g, smul_zero, Pi.zero_apply]
  -- Flat sections through `f` stay in the kernel of `Q`.
  have hQt : ∀ t : Fin B.length → ℂ, leviDistributionTransform B D c ν
      ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem (singletonParameter B s)
        (singletonParameter B t) f : Langlands.GeneralLinear N F → ℂ) = 0 := by
    intro t
    have h1 := congrArg Subtype.val (hQ.toLinearMap_shift χt hχt hχtmem s t f)
    rw [IsLeviQuotient.toLinearMap_apply_coe, IsLeviQuotient.shift_apply_coe,
      IsLeviQuotient.toLinearMap_apply_coe, hf] at h1
    rw [h1]
    funext g
    change (blockFlatWeight F B).toFun (t - s) g * 0 = 0
    rw [mul_zero]
  -- Analytic continuation in `t`.
  funext g
  let Λ := leviEvaluation (permutedShape B σ) (r' := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i))
    (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i)) hν'
    (permutedBlocks (singletonPermutation B σ) πt : Blocks F (singletons N)) 0 g
  let E : (Fin B.length → ℂ) → ℂ := fun t =>
    (blockFlatWeight F (permutedShape B σ)).toFun (permutedParameter σ t) g *
      Λ (landing χt hχt hχtmem χt' hχt' hχt'mem P (singletonParameter B s)
        (singletonParameter B t) f)
  have hE : ∀ t, E t = leviDistributionTransform (permutedShape B σ) (r := fun i => r (σ⁻¹ i))
      (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i)) (fun i => ν (σ⁻¹ i))
      ((P.num (singletonParameter B t)).1
        ((borelFlatWeight (F := F) (N := N)).shift χt hχt hχtmem (singletonParameter B s)
          (singletonParameter B t) f) : Langlands.GeneralLinear N F → ℂ) g := by
    intro t
    rw [num_shift_coe χt hχt hχtmem χt' hχt' hχt'mem P, permutedParameter_singletonParameter,
      ← blockFlatWeight_flat, leviDistributionTransform_flat _ _ _ _ hD' _ _
        (smooth_of_mem_inducedKFinite _)]
    rfl
  have hsp : Differentiable ℂ (singletonParameter B) := by
    change Differentiable ℂ fun t : Fin B.length → ℂ => fun p => t (B.coordinateBlock p)
    exact differentiable_pi.mpr fun p => differentiable_apply _
  have hEd : Differentiable ℂ E := by
    refine Differentiable.mul ?_ ((differentiable_landing χt hχt hχtmem χt' hχt' hχt'mem P
      (singletonParameter B s) Λ f).comp hsp)
    change Differentiable ℂ fun t : Fin B.length → ℂ => Complex.exp
      (∑ i, t (σ⁻¹ i) * ((blockFlatWeight F (permutedShape B σ)).L i g : ℂ))
    exact (Differentiable.fun_sum fun i _ => (differentiable_apply _).mul_const _).cexp
  have hE0 : E = fun _ => 0 :=
    Langlands.Analysis.eq_of_differentiable_eqOn_open hEd (differentiable_const 0)
      (isOpen_inversionCone σ (max c₁ c₂)) (inversionCone_nonempty σ (max c₁ c₂))
      fun t ht => by
        rw [hE, hcone t ht _ (hQt t)]
        rfl
  have := hE s
  rw [congrFun hE0 s, FlatWeight.shift_self] at this
  exact this.symm

end Langlands.NormalizedIntertwining.Archimedean
