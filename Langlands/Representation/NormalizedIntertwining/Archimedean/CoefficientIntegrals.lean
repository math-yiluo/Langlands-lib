import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientProperties

/-!
# The two sides of the adjoint identity as integrals of the coefficient function

At a point `k ∈ K`, `H(g(k), (A f)(k)) = ∫ Ψ(w⁻¹ n(x) k) dx` and
`H₀((A' g)(k), f(t k)) = ∫ Ψ(t⁻¹ n'(y) k) dy`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

local instance unitaryBorelCI {n : ℕ} : MeasurableSpace (unitaryCompact F n) := borel _
local instance unitaryBorelSpaceCI {n : ℕ} : BorelSpace (unitaryCompact F n) := ⟨rfl⟩
local instance unitarySecondCountableCI {n : ℕ} : SecondCountableTopology (unitaryCompact F n) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance unitaryCompactSpaceCI {n : ℕ} : CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

theorem exists_bound_of_continuous_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {c : Z → ℂ} (hc : Continuous c) : ∃ C, ∀ z, ‖c z‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set Z)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C, fun z => hC z (Set.mem_univ z)⟩

theorem continuous_orbitWeight (θ : LeviOrbitFamily F B) (y : B.Levi F) :
    Continuous fun k : (∀ i, unitaryCompact F (B.size i)) => ∏ i, θ i (y i) (k i) :=
  continuous_finsetProd _ fun i _ => (θ i (y i)).continuous.comp (continuous_apply i)

variable [MeasurableSpace F] [BorelSpace F] (σ : Equiv.Perm (Fin B.length))
  {μK : ∀ i, Measure (unitaryCompact F (B.size i))} [∀ i, IsFiniteMeasure (μK i)]
  {π : Blocks F B} {h : ∀ i, InvariantPositiveForm (π i).gkRep}

/-- **The forward Fubini exchange.** The functional of a tensor datum on the slice, read on the
Levi of `B`, of the intertwining integral of `σ` is the integral over `N_σ` of its values on the
slices of `f`. -/
theorem eval_slice_intertwining_forward {s : Fin B.length → ℂ} (μF : AdditiveHaarMeasure F)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μF σ π s A) (f : inducedKFinite π s) (D : TensorDatum μK h)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    D.eval (leviPullback σ (slice (permutedShape B σ) (permutedParameter σ s)
        (((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
          (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)) k)) =
      ∫ x, D.eval (slice B s (f : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * k))
        ∂(Measure.pi fun _ => μF.measure) := by
  have e : leviPullback σ (slice (permutedShape B σ) (permutedParameter σ s)
      (((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
        (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)) k) =
      fun m => ∫ x, slice B s (f : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * k) m
        ∂(Measure.pi fun _ => μF.measure) :=
    funext fun m => slice_intertwining_forward σ μF hA f k m
  rw [e]
  refine TensorDatum.eval_integral μK _ D _ fun a y => ?_
  have : FiniteDimensional ℂ (compactSpan (f : Langlands.GeneralLinear N F → ℂ)) :=
    (mem_kFiniteVectors_iff _ _ _).mp f.2.2
  have hc := (continuous_orbitWeight (D.term a).data y).mul
    (continuous_const (y := (inducingCharacter B s y)⁻¹))
  obtain ⟨C, hC⟩ := exists_bound_of_continuous_compact hc
  have hI := integrable_levi_inversion B σ μF.measure (Measure.pi μK) hc hC
    (ℓ := fun k : (∀ i, unitaryCompact F (B.size i)) =>
      fun i => (k i : Langlands.GeneralLinear (B.size i) F))
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
    (fun k i => (k i).2) y hk f.2.1.1.continuous (fun g => (hA f g).1)
  refine hI.congr (Filter.Eventually.of_forall fun p => ?_)
  have hχ : inducingCharacter B s (fun i => y i * ((p.1 i : unitaryCompact F (B.size i)) :
      Langlands.GeneralLinear (B.size i) F)) = inducingCharacter B s y :=
    inducingCharacter_mul_compact s y _ fun i => (p.1 i).2
  simp only [orbitIntegrand, slice, Pi.mul_apply]
  rw [hχ, mul_assoc]
  rfl

/-- **The reverse Fubini exchange.** -/
theorem eval_slice_intertwining_reverse {s₀ : Fin B.length → ℂ} (μF : AdditiveHaarMeasure F)
    {A' : InducedMap (B := permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s₀)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s₀))}
    (hA' : IsIntertwiningIntegral (B := permutedShape B σ) μF σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ s₀) A')
    (g : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s₀)) (D : TensorDatum μK h)
    {k : Langlands.GeneralLinear N F} (hk : k ∈ unitaryCompact F N) :
    D.eval (slice B s₀ (((A' : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s₀) →ₗ[ℂ]
          inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
            (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s₀))) g :
          Langlands.GeneralLinear N F → ℂ)) k) =
      ∫ y, D.eval (leviPullback σ (slice (permutedShape B σ) (permutedParameter σ s₀)
        (g : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ *
          inversionRadical F (permutedShape B σ) σ⁻¹ y * k)))
        ∂(Measure.pi fun _ => μF.measure) := by
  have e : slice B s₀ (((A' : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s₀) →ₗ[ℂ]
        inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
          (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ s₀))) g :
        Langlands.GeneralLinear N F → ℂ)) k =
      fun m => ∫ y, leviPullback σ (slice (permutedShape B σ) (permutedParameter σ s₀)
        (g : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ *
          inversionRadical F (permutedShape B σ) σ⁻¹ y * k)) m
        ∂(Measure.pi fun _ => μF.measure) :=
    funext fun m => slice_intertwining_reverse σ μF hA' g k m
  rw [e]
  refine TensorDatum.eval_integral μK _ D _ fun a y => ?_
  have : FiniteDimensional ℂ (compactSpan (g : Langlands.GeneralLinear N F → ℂ)) :=
    (mem_kFiniteVectors_iff _ _ _).mp g.2.2
  have hc := (continuous_orbitWeight (D.term a).data y).mul
    (continuous_const (y := (inducingCharacter (permutedShape B σ) (permutedParameter σ s₀)
      (permutedLevi B σ y))⁻¹))
  obtain ⟨C, hC⟩ := exists_bound_of_continuous_compact hc
  have hI := integrable_levi_inversion (permutedShape B σ) σ⁻¹ μF.measure (Measure.pi μK) hc hC
    (ℓ := fun k : (∀ i, unitaryCompact F (B.size i)) =>
      permutedLevi B σ fun i => (k i : Langlands.GeneralLinear (B.size i) F))
    (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply (σ⁻¹ j)))
    (fun k j => (k (σ⁻¹ j)).2) (permutedLevi B σ y) hk g.2.1.1.continuous (fun g' => (hA' g g').1)
  refine hI.congr (Filter.Eventually.of_forall fun p => ?_)
  have hχ : inducingCharacter (permutedShape B σ) (permutedParameter σ s₀)
      (permutedLevi B σ fun i => y i * ((p.1 i : unitaryCompact F (B.size i)) :
        Langlands.GeneralLinear (B.size i) F)) =
      inducingCharacter (permutedShape B σ) (permutedParameter σ s₀) (permutedLevi B σ y) :=
    inducingCharacter_mul_compact (permutedParameter σ s₀) (permutedLevi B σ y)
      (permutedLevi B σ fun i => ((p.1 i : unitaryCompact F (B.size i)) :
        Langlands.GeneralLinear (B.size i) F)) fun j => (p.1 (σ⁻¹ j)).2
  simp only [orbitIntegrand, slice, leviPullback, Pi.mul_apply]
  rw [hχ, mul_assoc]
  rfl

/-! ### The two sides at a point of `K` -/

section Pairing

variable [∀ i, SigmaFinite (μK i)] (κ : LeviTensor.CompactFactor F N)
  (hi : ∀ i (u : (π i).KFinite), ∃ θ, ∀ w : (π i).KFinite, (h i).inner u w =
    orbitFunctional (μK i) θ (w : Langlands.GeneralLinear (B.size i) F → ℂ))
  (hii : ∀ i (u v : (π i).KFinite)
      (θu θv : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      (∀ w : (π i).KFinite, (h i).inner v w =
        orbitFunctional (μK i) θv (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x)) =
        starRingEnd ℂ (orbitFunctional (μK i) θv
          (fun y => (u : Langlands.GeneralLinear (B.size i) F → ℂ) (y * x⁻¹))))
  {s : Fin B.length → ℂ} {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F)
  (E : ι → TensorDatum μK h)
  (H₀ : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
  (hH₀ : ∀ v w : ∀ i, (π i).KFinite,
    H₀ (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i))
  (μF : AdditiveHaarMeasure F) (f : inducedKFinite π s)
  (g : inducedKFinite (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i)))
  (hexp : ∀ k : unitaryCompact F N,
    slice B s (f : Langlands.GeneralLinear N F → ℂ) k =
      ∑ a, (f : Langlands.GeneralLinear N F → ℂ) (x a * k) • (E a).toFun)

include hi hii H₀ hH₀ hexp in
/-- **The left side at a point of `K`.** `H(g(k), (A f)(k)) = ∫_x Ψ(w⁻¹ n(x) k) dx`. -/
theorem pairing_forward
    (H : ((permutedShape B σ).Levi F → ℂ) →ₗ⋆[ℂ] ((permutedShape B σ).Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hH : ∀ v w : ∀ i, (permutedBlocks σ π i).KFinite,
      H (kFiniteProduct (permutedBlocks σ π) v) (kFiniteProduct (permutedBlocks σ π) w) =
        ∏ i, (h (σ⁻¹ i)).inner (v i) (w i))
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μF σ π s A) (k : unitaryCompact F N)
    (hgk : slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
      (g : Langlands.GeneralLinear N F → ℂ) k ∈ kFiniteLeviProduct (permutedBlocks σ π))
    (hAfk : slice (permutedShape B σ) (permutedParameter σ s)
      (((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
        (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)) k ∈
        kFiniteLeviProduct (permutedBlocks σ π)) :
    H (slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
        (g : Langlands.GeneralLinear N F → ℂ) k)
      (slice (permutedShape B σ) (permutedParameter σ s)
        (((A : inducedKFinite π s →ₗ[ℂ] inducedKFinite (permutedBlocks σ π)
          (permutedParameter σ s)) f : Langlands.GeneralLinear N F → ℂ)) k) =
      ∫ y, coefficientFunction κ σ s (permutedParameter σ fun i => -star (s i)) x E
        (f : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ y * k)
        ∂(Measure.pi fun _ => μF.measure) := by
  rw [apply_eq_apply_leviPullback σ h H₀ H hH₀ hH hgk hAfk]
  obtain ⟨Du, hDu⟩ := exists_tensorDatum hi (leviPullback_mem σ hgk)
  rw [← hDu, TensorDatum.apply_eq_eval H₀ hH₀ Du (leviPullback_mem σ hAfk),
    eval_slice_intertwining_forward σ μF hA f Du k.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine (coefficientFunction_of_gValue_eq κ σ s _ hii x E
    (unipotent_invariant_of_mem_inducedSpace f.2.1) hexp ?_).symm
  unfold gValue
  rw [show weylRepresentative F B σ * ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ y *
      (k : Langlands.GeneralLinear N F)) = inversionRadical F B σ y * k by group,
    slice_unipotent_mul _ (unipotent_invariant_of_mem_inducedSpace g.2.1)
      (inversionRadical_mem B σ y), hDu]

include hi hii hH₀ hexp in
/-- **The right side at a point of `K`.**
`H₀((A' g)(k), f(t k)) = ∫_y Ψ(t⁻¹ n'(y) k) dy`. -/
theorem pairing_reverse
    {A' : InducedMap (B := permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ fun i => -star (s i))
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) σ⁻¹ (permutedParameter σ fun i => -star (s i)))}
    (hA' : IsIntertwiningIntegral (B := permutedShape B σ) μF σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ fun i => -star (s i)) A')
    (hrep : ∀ z, ∃ (c : ℂ) (y : B.Levi F) (Du : TensorDatum μK h),
      gValue σ (permutedParameter σ fun i => -star (s i)) (g : Langlands.GeneralLinear N F → ℂ) z =
        c • rightShift y Du.toFun)
    (k : unitaryCompact F N)
    (hA'gk : slice B (fun i => -star (s i)) (((A' :
        inducedKFinite (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i)) →ₗ[ℂ]
          inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
            (permutedParameter (B := permutedShape B σ) σ⁻¹
              (permutedParameter σ fun i => -star (s i)))) g :
          Langlands.GeneralLinear N F → ℂ)) k ∈ kFiniteLeviProduct π)
    (hftk : slice B s (f : Langlands.GeneralLinear N F → ℂ)
      (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ * k) ∈
        kFiniteLeviProduct π) :
    H₀ (slice B (fun i => -star (s i)) (((A' :
        inducedKFinite (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i)) →ₗ[ℂ]
          inducedKFinite (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))
            (permutedParameter (B := permutedShape B σ) σ⁻¹
              (permutedParameter σ fun i => -star (s i)))) g :
          Langlands.GeneralLinear N F → ℂ)) k)
      (slice B s (f : Langlands.GeneralLinear N F → ℂ)
        (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ * k)) =
      ∫ y, coefficientFunction κ σ s (permutedParameter σ fun i => -star (s i)) x E
        (f : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F → ℂ)
        ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
          inversionRadical F (permutedShape B σ) σ⁻¹ y * k)
        ∂(Measure.pi fun _ => μF.measure) := by
  have hf := unipotent_invariant_of_mem_inducedSpace f.2.1
  rw [apply_eq_conj_apply h H₀ hH₀ hA'gk hftk]
  obtain ⟨Df, hDf⟩ := exists_tensorDatum hi hftk
  rw [← hDf, TensorDatum.apply_eq_eval H₀ hH₀ Df hA'gk,
    eval_slice_intertwining_reverse σ μF hA' g Df k.2, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have ht : reverseWeylProduct (F := F) B σ * reverseWeylProduct B σ = 1 :=
    reverseWeylProduct_mul_self B σ
  have htinv : (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ =
      weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ :=
    inv_eq_of_mul_eq_one_right ht
  have hz : slice B s (f : Langlands.GeneralLinear N F → ℂ)
      ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y * k) = Df.toFun := by
    have hmem := reverseRadicalPoint_mem_source (F := F) B σ y
    rw [reverseRadicalPoint_eq_inversionRadical] at hmem
    rw [hDf, show (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y * (k : Langlands.GeneralLinear N F) =
      ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y *
          (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)) *
        ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ * k)
      by group, slice_unipotent_mul s hf hmem, htinv]
  have e : weylRepresentative F B σ *
      ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y * (k : Langlands.GeneralLinear N F)) =
      (weylRepresentative F (permutedShape B σ) σ⁻¹)⁻¹ *
        inversionRadical F (permutedShape B σ) σ⁻¹ y * k := by group
  refine Eq.symm ((coefficientFunction_of_slice_eq κ σ s _ hii x E hf hexp hrep hz).trans ?_)
  exact congrArg (fun z => starRingEnd ℂ (Df.eval (leviPullback σ
    (slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
      (g : Langlands.GeneralLinear N F → ℂ) z)))) e

end Pairing

end Langlands.NormalizedIntertwining.Archimedean
