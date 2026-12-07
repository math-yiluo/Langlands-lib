import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPairing
import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

/-!
# Normalized operators are isometries at imaginary parameters

Assume the adjoint identity (`AdjointFor`, MW §I.1 (4)) and the cocycle relation
(`NormalizedCocycleFor`, MW §I.1 (1)). For unitarizable blocks and a parameter `s` with
`Re s_l = 0` for every `l`, at which `N(σ, π, ·)` and `N(σ⁻¹, σπ, ·)` have regular
presentations, the value `A = N(σ, π, s)` preserves the compact pairing:
`∫_K H(Af(k), Af(k)) dk = ∫_K H₀(f(k), f(k)) dk`. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate TensorProduct
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}
  {N : ℕ} {B : BlockShape N}

theorem neg_star_eq_self {s : Fin B.length → ℂ} (hs : ∀ l, (s l).re = 0) :
    (fun l => -star (s l)) = s := by
  funext l
  apply Complex.ext <;> simp [hs l]

/-- The value at `s` of a normalized presentation of `N(σ⁻¹, σπ, ·)` inverts the value of one
of `N(σ, π, ·)`, as functions on `GL_N(F)`, by the cocycle relation. -/
theorem value_comp_value_eq (hcoc : NormalizedCocycleFor F S) (a : Fˣ) {π : Blocks F B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ : Equiv.Perm (Fin B.length))
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P)
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ⁻¹)}
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) Q)
    {s : Fin B.length → ℂ} (hPs : P.den s ≠ 0) (hQs : Q.den (permutedParameter σ s) ≠ 0)
    (f : inducedKFinite π s) :
    (((Q.value (permutedParameter σ s)).1 ((P.value s).1 f) : inducedKFinite _ _) :
      Langlands.GeneralLinear N F → ℂ) = f := by
  obtain ⟨ds, P₀, hds, hP₀, hrel⟩ := hP
  have hP' : IsNormalizedPresentation S a σ π P := ⟨ds, P₀, hds, hP₀, hrel⟩
  obtain ⟨P₃, hP₃, hden, hnum⟩ : ∃ P₃ : MeromorphicFamily π (permutedBlocks (σ⁻¹ * σ) π) id
      (permutedParameter (σ⁻¹ * σ)),
      IsNormalizedPresentation S a (σ⁻¹ * σ) π P₃ ∧ P₃.den s = 1 ∧
        ∀ g : inducedKFinite π s, (((P₃.num s).1 g : inducedKFinite _ _) :
          Langlands.GeneralLinear N F → ℂ) = g := by
    rw [inv_mul_cancel]
    exact ⟨identityPresentation π, identityPresentation_isNormalized S a π hds, rfl,
      fun g => rfl⟩
  have hc := hcoc a N B π hπ σ σ⁻¹ P Q P₃ hP' hQ hP₃ s
  have key : (((Q.num (permutedParameter σ s)).1 ((P.num s).1 f) : inducedKFinite _ _) :
      Langlands.GeneralLinear N F → ℂ) =
      (P.den s * Q.den (permutedParameter σ s)) • (f : Langlands.GeneralLinear N F → ℂ) := by
    have h1 := congrArg (fun x : inducedKFinite _ _ => (x : Langlands.GeneralLinear N F → ℂ))
      (LinearMap.congr_fun hc f)
    simp only [hden, one_smul, LinearMap.comp_apply] at h1
    refine h1.trans ?_
    change (((P.den s * Q.den (permutedParameter σ s)) • (P₃.num s).1 f : inducedKFinite _ _) :
      Langlands.GeneralLinear N F → ℂ) = _
    rw [Submodule.coe_smul, hnum f]
  simp only [MeromorphicFamily.value, Submodule.coe_smul, LinearMap.smul_apply, map_smul]
  refine (congrArg (fun y => (P.den s)⁻¹ • (Q.den (permutedParameter σ s))⁻¹ • y) key).trans ?_
  rw [smul_smul, smul_smul, show (P.den s)⁻¹ * (Q.den (permutedParameter σ s))⁻¹ *
      (P.den s * Q.den (permutedParameter σ s)) = 1 by field_simp, one_smul]

/-- At a parameter with all exponents imaginary, the value of a regular normalized
presentation of `N(σ, π, ·)` preserves the compact pairings defined by invariant forms of the
blocks: `∫_K H(Af(k), Af(k)) dk = ∫_K H₀(f(k), f(k)) dk`. -/
theorem pairing_value_eq (hadj : AdjointFor F S) (hcoc : NormalizedCocycleFor F S) (a : Fˣ)
    {π : Blocks F B} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (h : ∀ i, InvariantPositiveForm (π i).gkRep)
    (hskew : ∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) (v w : (π i).KFinite),
      (h i).inner ((π i).gkLie (1 ⊗ₜ X) v) w + (h i).inner v ((π i).gkLie (1 ⊗ₜ X) w) = 0)
    (σ : Equiv.Perm (Fin B.length))
    (H₀ : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
    (H : ((permutedShape B σ).Levi F → ℂ) →ₗ⋆[ℂ] ((permutedShape B σ).Levi F → ℂ) →ₗ[ℂ] ℂ)
    (hH₀ : ∀ v w : ∀ i, (π i).KFinite,
      H₀ (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i))
    (hH : ∀ v w : ∀ i, (permutedBlocks σ π i).KFinite,
      H (kFiniteProduct (permutedBlocks σ π) v) (kFiniteProduct (permutedBlocks σ π) w) =
        ∏ i, (h (σ⁻¹ i)).inner (v i) (w i))
    [MeasurableSpace (unitaryCompact F N)] [BorelSpace (unitaryCompact F N)]
    (μ : Measure (unitaryCompact F N)) [μ.IsHaarMeasure]
    {s : Fin B.length → ℂ} (hs : ∀ l, (s l).re = 0)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation S a σ π P)
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ⁻¹)}
    (hQ : IsNormalizedPresentation S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π) Q)
    (hPs : P.den s ≠ 0) (hQs : Q.den (permutedParameter σ s) ≠ 0) (f : inducedKFinite π s) :
    ∫ k, H (slice (permutedShape B σ) (permutedParameter σ s)
        ((P.value s).1 f : Langlands.GeneralLinear N F → ℂ) k)
        (slice (permutedShape B σ) (permutedParameter σ s)
          ((P.value s).1 f : Langlands.GeneralLinear N F → ℂ) k) ∂μ =
      ∫ k, H₀ (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)
        (slice B s (f : Langlands.GeneralLinear N F → ℂ) k) ∂μ := by
  obtain rfl : ‹MeasurableSpace (unitaryCompact F N)› = borel _ := BorelSpace.measurable_eq
  have e : permutedParameter σ (fun i => -star (s i)) = permutedParameter σ s := by
    rw [neg_star_eq_self hs]
  have hA : IsNormalizedValue S a σ π s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have hQs' : Q.den (permutedParameter σ fun i => -star (s i)) ≠ 0 := by
    rw [e]
    exact hQs
  have hA' : IsNormalizedValue S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
      (permutedParameter σ fun i => -star (s i))
      (Q.value (permutedParameter σ fun i => -star (s i))) := ⟨Q, hQ, hQs', rfl⟩
  let g : inducedKFinite (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i)) :=
    ⟨(((P.value s).1 f : inducedKFinite _ _) : Langlands.GeneralLinear N F → ℂ), by
      rw [e]
      exact ((P.value s).1 f).2⟩
  have htransport : ∀ (t : Fin (permutedShape B σ).length → ℂ) (_ : t = permutedParameter σ s)
      (g' : inducedKFinite (permutedBlocks σ π) t),
      (g' : Langlands.GeneralLinear N F → ℂ) =
        (((P.value s).1 f : inducedKFinite _ _) : Langlands.GeneralLinear N F → ℂ) →
      (((Q.value t).1 g' : inducedKFinite _ _) : Langlands.GeneralLinear N F → ℂ) =
        (((Q.value (permutedParameter σ s)).1 ((P.value s).1 f) : inducedKFinite _ _) :
          Langlands.GeneralLinear N F → ℂ) := by
    intro t ht g' hg'
    subst ht
    rw [Subtype.ext hg']
  have hfun : (((Q.value (permutedParameter σ fun i => -star (s i))).1 g :
      inducedKFinite _ _) : Langlands.GeneralLinear N F → ℂ) = f :=
    (htransport _ e g rfl).trans (value_comp_value_eq hcoc a hπ σ hP hQ hPs hQs f)
  have heq1 : slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
      (g : Langlands.GeneralLinear N F → ℂ) = slice (permutedShape B σ) (permutedParameter σ s)
        (((P.value s).1 f : inducedKFinite _ _) : Langlands.GeneralLinear N F → ℂ) := by
    show slice _ (permutedParameter σ fun i => -star (s i))
      (((P.value s).1 f : inducedKFinite _ _) : Langlands.GeneralLinear N F → ℂ) = _
    rw [e]
  have hsl : ∀ k : unitaryCompact F N, slice B (fun i => -star (s i))
      (((Q.value (permutedParameter σ fun i => -star (s i))).1 g : inducedKFinite _ _) :
        Langlands.GeneralLinear N F → ℂ) k = slice B s (f : Langlands.GeneralLinear N F → ℂ) k :=
    fun k => (congrArg (fun φ => slice B (fun i => -star (s i)) φ
      (k : Langlands.GeneralLinear N F)) hfun).trans
      (by rw [neg_star_eq_self hs])
  have key := hadj a N B π hπ h hskew σ H₀ H hH₀ hH μ inferInstance s (P.value s) _ hA hA' f g
    fun k => ⟨slice_mem_kFiniteLeviProduct f k,
      (congrArg (· ∈ kFiniteLeviProduct π) (hsl k)).mpr (slice_mem_kFiniteLeviProduct f k),
      slice_mem_kFiniteLeviProduct _ k, by
      rw [heq1]
      exact slice_mem_kFiniteLeviProduct _ k⟩
  rw [heq1] at key
  refine key.trans (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
  exact congrArg (fun φ => H₀ φ (slice B s (f : Langlands.GeneralLinear N F → ℂ) k)) (hsl k)

end Langlands.NormalizedIntertwining.Archimedean
