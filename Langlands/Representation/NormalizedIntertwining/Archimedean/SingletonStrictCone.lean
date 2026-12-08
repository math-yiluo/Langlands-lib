import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonSphericalIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation

/-!
# Singleton presentations on the strict inversion cone

For blocks of size one given by characters with exponents `e`, every permutation `σ` has a
meromorphic presentation of `M(σ, π, ·)` that is regular, and whose value is the absolutely
convergent defining integral, at every `s` with `Re(s_i - s_j + e_i - e_j) > 0` for all
inversions `(i, j)` of `σ`. The presentation is built along a reduced decomposition from the
adjacent half-plane presentations; the integrals compose by Fubini, and convergence comes from
the positive spherical majorant.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

section Composition

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {σ τ : Equiv.Perm (Fin B.length)}

/-- The value of a composed family is the composite of the values of its factors. -/
theorem MeromorphicFamily.compPermuted_value
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) (t : Fin B.length → ℂ) :
    (P.compPermuted Q hadm hPs hQs).value t =
      HarishChandraPair.coefficientIntertwinersComp (P.value t)
        (Q.value (permutedParameter σ t)) := by
  apply Subtype.ext
  change (P.den t * Q.den (permutedParameter σ t))⁻¹ •
      (Q.num (permutedParameter σ t)).1.comp (P.num t).1 =
    ((Q.den (permutedParameter σ t))⁻¹ • (Q.num (permutedParameter σ t)).1).comp
      ((P.den t)⁻¹ • (P.num t).1)
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_inv, mul_comm]

/-- The composed family is regular wherever both factors are regular. -/
theorem MeromorphicFamily.compPermuted_isRegularAt
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep)
    {s : Fin B.length → ℂ} (hPs : P.IsRegularAt s)
    (hQs : Q.IsRegularAt (permutedParameter σ s)) {t : Fin B.length → ℂ}
    (hPt : P.IsRegularAt t) (hQt : Q.IsRegularAt (permutedParameter σ t)) :
    (P.compPermuted Q hadm hPs hQs).IsRegularAt t :=
  mul_ne_zero hPt hQt

variable [MeasurableSpace F] [BorelSpace F]

/-- Fubini for a length-additive product: if the defining integrand of `M(τσ, π, s)` is
integrable, then the composite of two maps given by the integrals of `σ` and `τ` is given by
the integral of `τσ`. -/
theorem IsIntertwiningIntegral.compPermuted {μ : AdditiveHaarMeasure F} {s : Fin B.length → ℂ}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {A₁ : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    {A₂ : InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s))}
    (h₁ : IsIntertwiningIntegral μ σ π s A₁)
    (h₂ : IsIntertwiningIntegral (B := permutedShape B σ) μ τ (permutedBlocks σ π)
      (permutedParameter σ s) A₂)
    (hint : ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F),
      Integrable (fun z => (f : Langlands.GeneralLinear N F → ℂ)
        (inversionIntegralArgument (B := B) (τ * σ) z g)) (Measure.pi fun _ => μ.measure)) :
    IsIntertwiningIntegral μ (τ * σ) π s (HarishChandraPair.coefficientIntertwinersComp A₁ A₂) := by
  intro f g
  let C := permutedShape B σ
  let X := InversionCoordinates B σ → F
  let Y := InversionCoordinates C τ → F
  let Z := InversionCoordinates B (τ * σ) → F
  let μX : Measure X := Measure.pi fun _ => μ.measure
  let μY : Measure Y := Measure.pi fun _ => μ.measure
  let μZ : Measure Z := Measure.pi fun _ => μ.measure
  obtain ⟨c, hc, harg⟩ := exists_measurePreserving_inversionArgument (B := B) μ hlen
  change MeasurePreserving c (μX.prod μY) μZ at hc
  let φ : Langlands.GeneralLinear N F → ℂ := f
  have hφ : Continuous φ := f.2.1.1.continuous
  let gY (y : Y) := inversionIntegralArgument (B := C) τ y g
  let total (z : Z) := φ (inversionIntegralArgument (B := B) (τ * σ) z g)
  let fib (xy : X × Y) := φ (inversionIntegralArgument (B := B) σ xy.1 (gY xy.2))
  have htotal : Continuous total := hφ.comp (continuous_inversionIntegralArgument _ _)
  have hcomp : total ∘ c = fib := funext fun xy => congrArg φ (harg xy g)
  have hItotal : Integrable total μZ := hint f g
  have hIfib : Integrable fib (μX.prod μY) := by
    rw [← hcomp]
    exact (hc.integrable_comp htotal.aestronglyMeasurable).mpr hItotal
  refine ⟨hItotal, ?_⟩
  have hmap : (∫ z, total z ∂μZ) = ∫ xy, (total ∘ c) xy ∂(μX.prod μY) := by
    rw [← hc.map_eq] at hItotal ⊢
    exact integral_map hc.measurable.aemeasurable hItotal.aestronglyMeasurable
  change (∫ z, total z ∂μZ) = _
  rw [hmap, hcomp, integral_prod_symm fib hIfib]
  have hinner (y : Y) : (∫ x, fib (x, y) ∂μX) =
      ((A₁.1 f : inducedKFinite (permutedBlocks σ π) (permutedParameter σ s)) :
        Langlands.GeneralLinear N F → ℂ) (gY y) :=
    (h₁ f (gY y)).2
  simp_rw [hinner]
  exact (h₂ (A₁.1 f) g).2

end Composition

section Bound

variable {F : Type} [RCLike F] {n : ℕ} {π : Blocks F (singletons n)}
  (χ : ∀ a : Fin (singletons n).length, Langlands.GeneralLinear ((singletons n).size a) F →* ℂˣ)

/-- If `‖χ_a(x)‖ = |x|_F^{r_a}`, the inducing multiplier of the characters at `s` has the norm
of the inducing character at the real exponents `Re s_a + r_a`. -/
theorem norm_characterInducingMultiplier (r : Fin n → ℝ)
    (hnorm : ∀ a x, ‖(χ a x : ℂ)‖ =
      (((normalizedDeterminantAbs F 1 x : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ r a)
    (s : Fin n → ℂ) (m : (singletons n).Levi F) :
    ‖characterInducingMultiplier χ s m‖ =
      ‖inducingCharacter (singletons n) (fun a => (((s a).re + r a : ℝ) : ℂ)) m‖ := by
  simp only [characterInducingMultiplier, inducingCharacter, norm_mul, norm_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hx : 0 < (((normalizedDeterminantAbs F 1 (m a) : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_cpow_eq_rpow_re_of_pos hx, hnorm,
    ← Real.rpow_add hx]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re]
  ring

/-- A compact-finite vector of the induced representation of character blocks with
`‖χ_a(x)‖ = |x|_F^{r_a}` is bounded by a multiple of the positive spherical section with real
exponents `Re s_a + r_a`. -/
theorem exists_norm_le_singletonSpherical
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    (r : Fin n → ℝ)
    (hnorm : ∀ a x, ‖(χ a x : ℂ)‖ =
      (((normalizedDeterminantAbs F 1 x : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ r a)
    {s : Fin n → ℂ} (f : inducedKFinite π s) :
    ∃ M : ℝ, ∀ g, ‖(f : Langlands.GeneralLinear n F → ℂ) g‖ ≤
      M * singletonSpherical (fun a => (s a).re + r a) g := by
  obtain ⟨M, hM⟩ := (isCompact_unitaryCompact_set F n).exists_bound_of_continuousOn
    (f := (f : Langlands.GeneralLinear n F → ℂ)) f.2.1.1.continuous.continuousOn
  refine ⟨M, fun g => ?_⟩
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := singletons n) g
  have h1 : (f : Langlands.GeneralLinear n F → ℂ)
      (u.val * (singletons n).leviEmbedding F m * k.val) =
        characterInducingMultiplier χ s m * (f : Langlands.GeneralLinear n F → ℂ) k.val := by
    rw [mul_assoc]
    refine ((f.2.1.2 []).1 u.val u.2 _).trans ?_
    exact inducedKFinite_character_covariance χ hχ f m k.val
  have h2 := singletonSpherical_apply_iwasawa (F := F) (fun a => (s a).re + r a) u m k
  have h3 : ‖inducingCharacter (singletons n) (fun a => (((s a).re + r a : ℝ) : ℂ)) m‖ =
      singletonSpherical (fun a => (s a).re + r a)
        (u.val * (singletons n).leviEmbedding F m * k.val) := by
    rw [← h2, Complex.norm_real, Real.norm_of_nonneg (singletonSpherical_pos _ _).le]
  rw [h1, norm_mul, norm_characterInducingMultiplier χ r hnorm, h3, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM k.val k.2) (singletonSpherical_pos _ _).le

variable [MeasurableSpace F] [BorelSpace F]

/-- Convergence of the positive spherical integral at the exponents `Re s_a + r_a` gives
integrability of the intertwining integrand of every compact-finite vector. -/
theorem integrable_of_singletonSphericalIntegral
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    (r : Fin n → ℝ)
    (hnorm : ∀ a x, ‖(χ a x : ℂ)‖ =
      (((normalizedDeterminantAbs F 1 x : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ r a)
    {μ : AdditiveHaarMeasure F} {σ : Equiv.Perm (Fin n)} {s : Fin n → ℂ}
    (hsph : IsSingletonSphericalIntegral μ σ (fun a => (s a).re + r a))
    (f : inducedKFinite π s) (g : Langlands.GeneralLinear n F) :
    Integrable (fun x => (f : Langlands.GeneralLinear n F → ℂ)
      (inversionIntegralArgument (B := singletons n) σ x g)) (Measure.pi fun _ => μ.measure) := by
  obtain ⟨C, _, hC⟩ := hsph
  obtain ⟨M, hM⟩ := exists_norm_le_singletonSpherical χ hχ r hnorm f
  refine ((hC g).1.const_mul M).mono'
    ((f.2.1.1.continuous.comp (continuous_inversionIntegralArgument _ _)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  exact hM _

end Bound

section Characters

variable {n : ℕ}

/-- The real singleton character has absolute value `|x|_ℝ^{Re e_a}`. -/
theorem norm_realSingletonChar (d : Fin n → RealCharacterData) (a : Fin n)
    (x : Langlands.GeneralLinear 1 ℝ) :
    ‖(realSingletonChar d a x : ℂ)‖ =
      (((normalizedDeterminantAbs ℝ 1 x : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (d a).exponent.re := by
  have hx : 0 < |(x : Matrix (Fin 1) (Fin 1) ℝ).det| :=
    abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero x)
  change ‖((d a).character (Matrix.GeneralLinearGroup.det x) : ℂ)‖ = _
  rw [(d a).character_eq, Matrix.GeneralLinearGroup.val_det_apply,
    normalizedDeterminantAbs_apply, Module.finrank_self, pow_one, Real.norm_eq_abs, norm_mul,
    norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_abs, div_self hx.ne', one_pow, one_mul]

/-- The complex singleton character has absolute value `|x|_ℂ^{Re e_a}`, where
`|x|_ℂ = |x|²` is the normalized absolute value. -/
theorem norm_complexSingletonChar (d : Fin n → ComplexCharacterData) (a : Fin n)
    (x : Langlands.GeneralLinear 1 ℂ) :
    ‖(complexSingletonChar d a x : ℂ)‖ =
      (((normalizedDeterminantAbs ℂ 1 x : ℝ≥0ˣ) : ℝ≥0) : ℝ) ^ (d a).exponent.re := by
  have hx : 0 < ‖(x : Matrix (Fin 1) (Fin 1) ℂ).det‖ :=
    norm_pos_iff.mpr (Matrix.GeneralLinearGroup.det_ne_zero x)
  change ‖((d a).character (Matrix.GeneralLinearGroup.det x) : ℂ)‖ = _
  rw [(d a).character_eq, Matrix.GeneralLinearGroup.val_det_apply,
    normalizedDeterminantAbs_apply, Complex.finrank_real_complex, norm_mul, norm_zpow,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_div, Complex.norm_real, norm_norm,
    div_self hx.ne', one_zpow, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  simp [Complex.mul_re]

end Characters

section Cone

/-- A product of nonzero entire functions of the individual inversion differences. -/
def IsInversionProduct {m : ℕ} (σ : Equiv.Perm (Fin m)) (D : (Fin m → ℂ) → ℂ) : Prop :=
  ∃ d : Fin m × Fin m → ℂ → ℂ,
    (∀ ab ∈ permutationInversions m σ, Differentiable ℂ (d ab) ∧ d ab ≠ 0) ∧
    ∀ s, D s = ∏ ab ∈ permutationInversions m σ, d ab (s ab.1 - s ab.2)

variable {F : Type} [RCLike F] [MeasurableSpace F] {n : ℕ}

/-- A presentation of `M(σ, π, ·)` that is regular, and whose value is given by the convergent
defining integral, at every `s` with `Re(s_i - s_j + e_i - e_j) > 0` for every inversion
`(i, j)` of `σ`. -/
def IsStrictConePresentation (μ : AdditiveHaarMeasure F) (e : Fin n → ℂ)
    (σ : Equiv.Perm (Fin (singletons n).length)) (π : Blocks F (singletons n))
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∀ s : Fin n → ℂ,
    (∀ ij ∈ permutationInversions n σ, 0 < (s ij.1 - s ij.2 + e ij.1 - e ij.2).re) →
      P.IsRegularAt s ∧ IsIntertwiningIntegral μ σ π s (P.value s)

/-- A strict-cone presentation is an unnormalized presentation, with threshold
`∑_k |Re e_k|`. -/
theorem IsStrictConePresentation.isUnnormalizedPresentation {μ : AdditiveHaarMeasure F}
    {e : Fin n → ℂ} {σ : Equiv.Perm (Fin (singletons n).length)} {π : Blocks F (singletons n)}
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsStrictConePresentation μ e σ π P) : IsUnnormalizedPresentation μ σ π P := by
  refine ⟨∑ k, |(e k).re|, fun s hs => hP s fun ij hij => ?_⟩
  have h := hs ij hij
  have hne : ij.1 ≠ ij.2 := ((mem_permutationInversions_iff _ _ _).mp hij).1.ne
  have h2 : |(e ij.1).re| + |(e ij.2).re| ≤ ∑ k, |(e k).re| := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => |(e k).re|)
      (Finset.subset_univ {ij.1, ij.2}) (fun _ _ _ => abs_nonneg _)
    rwa [Finset.sum_pair hne] at hsub
  have h3 := neg_abs_le (e ij.1).re
  have h4 := le_abs_self (e ij.2).re
  simp only [Complex.add_re, Complex.sub_re] at h ⊢
  linarith

private theorem identityPresentation_isStrictCone (μ : AdditiveHaarMeasure F) (e : Fin n → ℂ)
    (π : Blocks F (singletons n)) :
    IsStrictConePresentation μ e 1 π (identityPresentation π) := by
  obtain ⟨c, hc⟩ := identityPresentation_isUnnormalized μ π
  exact fun s _ => hc s fun ij hij => by simp [permutationInversions_id_eq_empty] at hij

variable [BorelSpace F]

/-- Strict-cone presentations for every permutation, from adjacent half-plane presentations and
convergence of the defining integrals, for any class of singleton data stable under permuting
the blocks. -/
private theorem exists_isStrictConePresentation_of_adjacent (μ : AdditiveHaarMeasure F)
    (Good : Blocks F (singletons n) → (Fin n → ℂ) → Prop)
    (hperm : ∀ π e (τ : Equiv.Perm (Fin n)), Good π e →
      Good (permutedBlocks τ π) (fun k => e (τ⁻¹ k)))
    (hadm : ∀ π e, Good π e → ∀ k, IsAdmissibleGKModule (π k).gkRep)
    (hadj : ∀ π e, Good π e → ∀ i j : Fin n, j.val = i.val + 1 →
      ∃ (P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j))) (r : ℂ → ℂ),
        IsAdjacentPresentationOnHalfPlane μ e P ∧ Differentiable ℂ r ∧ r ≠ 0 ∧
          ∀ s, P.den s = r (s i - s j))
    (hint : ∀ π e, Good π e → ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℂ),
      (∀ ij ∈ permutationInversions n σ, 0 < (s ij.1 - s ij.2 + e ij.1 - e ij.2).re) →
      ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear n F),
        Integrable (fun x => (f : Langlands.GeneralLinear n F → ℂ)
          (inversionIntegralArgument (B := singletons n) σ x g)) (Measure.pi fun _ => μ.measure))
    (σ : Equiv.Perm (Fin n)) (π : Blocks F (singletons n)) (e : Fin n → ℂ) (hπ : Good π e) :
    ∃ P, IsStrictConePresentation μ e σ π P ∧ IsInversionProduct σ P.den := by
  suffices h : ∀ k (σ : Equiv.Perm (Fin n)), permutationInversionCount n σ = k →
      ∀ π e, Good π e → ∃ P, IsStrictConePresentation μ e σ π P ∧ IsInversionProduct σ P.den from
    h _ σ rfl π e hπ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear σ π e hπ
    intro σ hk π e hπ
    by_cases hσ : σ = 1
    · subst σ
      refine ⟨identityPresentation π, identityPresentation_isStrictCone μ e π, fun _ _ => 1,
        ?_, fun s => ?_⟩
      · simp [permutationInversions_id_eq_empty]
      · change (1 : ℂ) = _
        simp [permutationInversions_id_eq_empty]
    have hd : ∃ i j : Fin n, i.val + 1 = j.val ∧ σ j < σ i := by
      cases n with
      | zero => exact (hσ (Subsingleton.elim _ _)).elim
      | succ _ => exact PositiveSpherical.exists_descent hσ
    obtain ⟨i, j, hij, hd⟩ := hd
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount n (σ * τ) + 1 = permutationInversionCount n σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount n ((σ * τ) * τ) =
        permutationInversionCount n (σ * τ) + permutationInversionCount n τ := by
      rw [hprod, show permutationInversionCount n τ = 1 from
        permutationInversionCount_simpleReflection hij]
      exact hcount.symm
    have hlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions n σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    obtain ⟨hinv, hdisj⟩ := permutationInversions_mul_of_length_additive (σ * τ) τ hlen
    have hsplit (s : Fin n → ℂ)
        (hs : ∀ ij ∈ permutationInversions n σ, 0 < (s ij.1 - s ij.2 + e ij.1 - e ij.2).re) :
        0 < (s i - s j + e i - e j).re ∧
          ∀ ab ∈ permutationInversions n (σ * τ),
            0 < (permutedParameter (B := singletons n) τ s ab.1 -
              permutedParameter (B := singletons n) τ s ab.2 +
                e (τ⁻¹ ab.1) - e (τ⁻¹ ab.2)).re := by
      refine ⟨hs _ hpair, fun ab hab => hs (τ⁻¹ ab.1, τ⁻¹ ab.2) ?_⟩
      rw [← hprod, hinv]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    let s₀ : Fin n → ℂ := fun k => -((k : ℕ) : ℂ) - e k
    have hs₀ : ∀ ij ∈ permutationInversions n σ,
        0 < (s₀ ij.1 - s₀ ij.2 + e ij.1 - e ij.2).re := by
      intro ij hij
      have hlt := ((mem_permutationInversions_iff _ _ _).mp hij).1
      have hlt' : ((ij.1 : ℕ) : ℝ) < ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
      simp only [s₀, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      linarith
    have hπτ := hperm π e τ hπ
    obtain ⟨P, p, hP, hp, hp₀, hPden⟩ := hadj π e hπ i j hij.symm
    obtain ⟨Q, hQ, q, hq, hQden⟩ :=
      ih _ (by omega) (σ * τ) rfl (permutedBlocks τ π) (fun k => e (τ⁻¹ k)) hπτ
    have hadmτ := hadm _ _ hπτ
    obtain ⟨h₀P, h₀Q⟩ := hsplit s₀ hs₀
    let W := P.compPermuted (τ := σ * τ) Q hadmτ (hP s₀ h₀P).1 (hQ _ h₀Q).1
    let d (ab : Fin n × Fin n) : ℂ → ℂ :=
      if ab ∈ permutationInversions n τ then p else q (permutationOnPairs τ ab)
    have hdleft (ab : Fin n × Fin n) (hab : ab ∈ permutationInversions n (σ * τ)) :
        d (permutationOnPairs τ.symm ab) = q ab := by
      have hmem : permutationOnPairs τ.symm ab ∈
          (permutationInversions n (σ * τ)).map (permutationOnPairs τ.symm).toEmbedding :=
        Finset.mem_map.mpr ⟨ab, hab, rfl⟩
      have hnot : permutationOnPairs τ.symm ab ∉ permutationInversions n τ :=
        fun h => Finset.disjoint_left.mp hdisj h hmem
      simp only [d, hnot, ↓reduceIte]
      have he : permutationOnPairs τ (permutationOnPairs τ.symm ab) = ab := by
        change (τ (τ.symm ab.1), τ (τ.symm ab.2)) = ab
        simp
      rw [he]
    rw [← hprod]
    refine ⟨W, ?_, d, ?_, ?_⟩
    · intro s hs
      rw [hprod] at hs
      obtain ⟨hsP, hsQ⟩ := hsplit s hs
      refine ⟨MeromorphicFamily.compPermuted_isRegularAt P Q hadmτ _ _ (hP s hsP).1
        (hQ _ hsQ).1, ?_⟩
      rw [MeromorphicFamily.compPermuted_value]
      refine IsIntertwiningIntegral.compPermuted hlen (hP s hsP).2 (hQ _ hsQ).2 ?_
      rw [hprod]
      exact hint π e hπ σ s hs
    · intro ab hab
      rw [hinv] at hab
      rcases Finset.mem_union.mp hab with hright | hleft
      · simpa only [d, hright, ↓reduceIte] using And.intro hp hp₀
      · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_map.mp hleft
        change Differentiable ℂ (d (permutationOnPairs τ.symm cd)) ∧
          d (permutationOnPairs τ.symm cd) ≠ 0
        rw [hdleft cd hcd]
        exact hq cd hcd
    · intro s
      change P.den s * Q.den (permutedParameter (B := singletons n) τ s) = _
      rw [hQden, prod_permutationInversions_mul_of_length_additive _ _ hlen]
      congr 1
      · rw [show permutationInversions n τ = {(i, j)} from permutationInversions_adjacentSwap hij,
          Finset.prod_singleton, hPden]
        have hmem : (i, j) ∈ permutationInversions n τ :=
          mem_permutationInversions_adjacentPerm hij.symm
        simp only [d, hmem, ↓reduceIte]
      · apply Finset.prod_congr rfl
        intro ab hab
        rw [hdleft ab hab]
        rfl

end Cone

section Singletons

variable {n : ℕ}

/-- A strict-cone presentation for real singleton character blocks whose denominator is a
product of entire functions of the individual inversion differences. -/
theorem exists_real_singleton_strictConePresentation_with_denominator
    (μ : AdditiveHaarMeasure ℝ)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsStrictConePresentation μ (fun k => (d k).exponent) σ π P ∧
      IsInversionProduct σ P.den := by
  let Good (π : Blocks ℝ (singletons n)) (e : Fin n → ℂ) : Prop :=
    ∃ d : Fin n → RealCharacterData, e = (fun k => (d k).exponent) ∧
      (∀ a, IsAdmissibleGKModule (π a).gkRep) ∧
      (∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1) ∧
      (∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
  refine exists_isStrictConePresentation_of_adjacent μ Good ?_ ?_ ?_ ?_ σ π _
    ⟨d, rfl, hadm, hχ, hχmem⟩
  · rintro π e τ ⟨d, rfl, hadm, hχ, hχmem⟩
    exact ⟨fun k => d (τ⁻¹ k), rfl, fun a => hadm (τ⁻¹ a), fun a => hχ (τ⁻¹ a),
      fun a => hχmem (τ⁻¹ a)⟩
  · rintro π e ⟨d, rfl, hadm, -, -⟩
    exact hadm
  · rintro π e ⟨d, rfl, -, hχ, hχmem⟩ i j hij
    obtain ⟨P, hP, -, r, hr, hr₀, hden⟩ :=
      exists_real_adjacentSingleton_strictPresentation_with_denominator hij d hχ hχmem μ
    exact ⟨P, r, hP, hr, hr₀, hden⟩
  · rintro π e ⟨d, rfl, -, hχ, -⟩ σ s hs f g
    refine integrable_of_singletonSphericalIntegral (realSingletonChar d) hχ
      (fun k => (d k).exponent.re) (norm_realSingletonChar d) ?_ f g
    refine isSingletonSphericalIntegral_real μ σ _ fun ij hij => ?_
    have h := hs ij hij
    simp only [Complex.add_re, Complex.sub_re] at h
    linarith

/-- A strict-cone presentation for complex singleton character blocks whose denominator is a
product of entire functions of the individual inversion differences. -/
theorem exists_complex_singleton_strictConePresentation_with_denominator
    (μ : AdditiveHaarMeasure ℂ)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsStrictConePresentation μ (fun k => (d k).exponent) σ π P ∧
      IsInversionProduct σ P.den := by
  let Good (π : Blocks ℂ (singletons n)) (e : Fin n → ℂ) : Prop :=
    ∃ d : Fin n → ComplexCharacterData, e = (fun k => (d k).exponent) ∧
      (∀ a, IsAdmissibleGKModule (π a).gkRep) ∧
      (∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1) ∧
      (∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
  refine exists_isStrictConePresentation_of_adjacent μ Good ?_ ?_ ?_ ?_ σ π _
    ⟨d, rfl, hadm, hχ, hχmem⟩
  · rintro π e τ ⟨d, rfl, hadm, hχ, hχmem⟩
    exact ⟨fun k => d (τ⁻¹ k), rfl, fun a => hadm (τ⁻¹ a), fun a => hχ (τ⁻¹ a),
      fun a => hχmem (τ⁻¹ a)⟩
  · rintro π e ⟨d, rfl, hadm, -, -⟩
    exact hadm
  · rintro π e ⟨d, rfl, -, hχ, hχmem⟩ i j hij
    obtain ⟨P, hP, -, r, hr, hr₀, hden⟩ :=
      exists_complex_adjacentSingleton_strictPresentation_with_denominator hij d hχ hχmem μ
    exact ⟨P, r, hP, hr, hr₀, hden⟩
  · rintro π e ⟨d, rfl, -, hχ, -⟩ σ s hs f g
    refine integrable_of_singletonSphericalIntegral (complexSingletonChar d) hχ
      (fun k => (d k).exponent.re) (norm_complexSingletonChar d) ?_ f g
    refine isSingletonSphericalIntegral_complex μ σ _ fun ij hij => ?_
    have h := hs ij hij
    simp only [Complex.add_re, Complex.sub_re] at h
    linarith

/-- Real singleton character blocks have presentations given by the defining integrals
on the strict inversion cone. -/
theorem exists_real_singleton_strictConePresentation (μ : AdditiveHaarMeasure ℝ)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsStrictConePresentation μ (fun k => (d k).exponent) σ π P := by
  obtain ⟨P, hP, _⟩ :=
    exists_real_singleton_strictConePresentation_with_denominator μ d hadm hχ hχmem σ
  exact ⟨P, hP⟩

/-- Complex singleton character blocks have presentations given by the defining integrals
on the strict inversion cone. -/
theorem exists_complex_singleton_strictConePresentation (μ : AdditiveHaarMeasure ℂ)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsStrictConePresentation μ (fun k => (d k).exponent) σ π P := by
  obtain ⟨P, hP, _⟩ :=
    exists_complex_singleton_strictConePresentation_with_denominator μ d hadm hχ hχmem σ
  exact ⟨P, hP⟩

end Singletons

end Langlands.NormalizedIntertwining.Archimedean
