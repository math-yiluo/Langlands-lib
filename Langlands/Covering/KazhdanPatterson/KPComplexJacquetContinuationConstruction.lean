import Langlands.Covering.KazhdanPatterson.KPComplexFlatFamily
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningConvergenceStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleJacquetFunctionalEquationStatement
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# Entire continuations of the Jacquet integral of `GL_r(ℂ)`

From the convergence of the intertwining integrals (`KPComplexIntertwiningConvergenceStatement`) and
the entire continuation of the Jacquet integral in each flat family
(`KPComplexJacquetEntireContinuationStatement`), this module constructs, for every `k`, an entire
continuation `Λ` of the Jacquet integral in the sense of `IsKPComplexEntireJacquetContinuation`
(`exists_isKPComplexEntireJacquetContinuation`): a family of linear forms `Λ s` such that
`s ↦ Λ s (F s)` is the entire continuation of `s ↦ ∫ F s` for every flat family `F`.

The construction: the flat families form a subspace `V`; the continuation `c_F` of a flat family
is unique (two entire functions on `ℂ^r` agreeing on the open dominant region agree), hence linear
in `F`; evaluation `F ↦ F s` is injective on `V` (a flat family is determined by one member), so it
has a linear left inverse `L_s`, and `Λ s = (F ↦ c_F(s)) ∘ L_s`.

It also proves:

* the regions `kpComplexIntertwiningRegion σ` are open, convex and contain the dominant region,
  which is `kpComplexIntertwiningRegion Fin.revPerm`;
* the Jacquet integrand is integrable at dominant parameters
  (`integrable_kpComplexCoordinateJacquetIntegrand_of_dominant`), so the Jacquet integral is linear there;
* an entire continuation is a continuation in the sense of `IsKPComplexJacquetContinuation`, two
  entire continuations agree on the `U(r)`-finite functions, and an arbitrary continuation agrees
  with an entire one, on each flat family, on an open dense set.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate Manifold

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear (InversionRoot inversionCoordinates)
open Langlands.Analysis.Meromorphic

variable {r : ℕ}

/-! ## The regions -/

theorem kpComplexIntertwiningRegion_eq_iInter (σ : Equiv.Perm (Fin r)) :
    kpComplexIntertwiningRegion σ =
      ⋂ i : Fin r, ⋂ j : Fin r, {s : Fin r → ℂ | i < j → σ j < σ i → 0 < (s i - s j).re} := by
  ext s
  simp [kpComplexIntertwiningRegion]

theorem kpComplexIntertwiningRegion_isOpen (σ : Equiv.Perm (Fin r)) :
    IsOpen (kpComplexIntertwiningRegion σ) := by
  rw [kpComplexIntertwiningRegion_eq_iInter]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j ∧ σ j < σ i
  · simp only [hij.1, hij.2, true_implies]
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  · have : {s : Fin r → ℂ | i < j → σ j < σ i → 0 < (s i - s j).re} = univ := by
      ext s
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h₁ h₂
      exact absurd ⟨h₁, h₂⟩ hij
    rw [this]
    exact isOpen_univ

theorem convex_kpComplexIntertwiningRegion (σ : Equiv.Perm (Fin r)) :
    Convex ℝ (kpComplexIntertwiningRegion σ) := by
  rw [kpComplexIntertwiningRegion_eq_iInter]
  refine convex_iInter fun i => convex_iInter fun j => ?_
  by_cases hij : i < j ∧ σ j < σ i
  · simp only [hij.1, hij.2, true_implies]
    refine convex_halfSpace_gt ⟨fun x y => ?_, fun c x => ?_⟩ 0
    · simp only [Pi.add_apply, Complex.add_re, Complex.sub_re]
      ring
    · simp only [Pi.smul_apply, Complex.real_smul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
      ring
  · have : {s : Fin r → ℂ | i < j → σ j < σ i → 0 < (s i - s j).re} = univ := by
      ext s
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      intro h₁ h₂
      exact absurd ⟨h₁, h₂⟩ hij
    rw [this]
    exact convex_univ

theorem kpComplexDominantRegion_subset (σ : Equiv.Perm (Fin r)) :
    kpComplexDominantRegion r ⊆ kpComplexIntertwiningRegion σ :=
  fun _ hs i j hij _ => hs i j hij

theorem kpComplexIntertwiningRegion_revPerm :
    kpComplexIntertwiningRegion (Fin.revPerm : Equiv.Perm (Fin r)) = kpComplexDominantRegion r := by
  refine Subset.antisymm (fun s hs i j hij => hs i j hij ?_) (kpComplexDominantRegion_subset _)
  simpa [Fin.revPerm_apply] using hij

/-- The point `s_i = -i` is dominant. -/
private theorem kpComplexDominantRegion_nonempty : (kpComplexDominantRegion r).Nonempty := by
  refine ⟨fun i => -((i : ℕ) : ℂ), fun i j hij => ?_⟩
  have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  linarith

private theorem isOpen_kpComplexDominantRegion : IsOpen (kpComplexDominantRegion r) := by
  rw [← kpComplexIntertwiningRegion_revPerm]
  exact kpComplexIntertwiningRegion_isOpen _

theorem kpComplexIntertwiningRegion_nonempty (σ : Equiv.Perm (Fin r)) :
    (kpComplexIntertwiningRegion σ).Nonempty :=
  kpComplexDominantRegion_nonempty.mono (kpComplexDominantRegion_subset σ)

/-- Two entire functions on `ℂ^r` that agree at the dominant parameters are equal. -/
theorem eq_of_differentiable_of_eqOn_dominant {c c' : (Fin r → ℂ) → ℂ}
    (hc : Differentiable ℂ c) (hc' : Differentiable ℂ c')
    (h : ∀ s ∈ kpComplexDominantRegion r, c s = c' s) : c = c' := by
  obtain ⟨y, hy⟩ := kpComplexDominantRegion_nonempty (r := r)
  have hev : c =ᶠ[𝓝 y] c' := Filter.mem_of_superset (isOpen_kpComplexDominantRegion.mem_nhds hy) h
  funext s
  exact eqOn_of_isPreconnected_of_eventuallyEq hc.differentiableOn hc'.differentiableOn isOpen_univ
    isPreconnected_univ (mem_univ y) hev (mem_univ s)

/-! ## The Jacquet integral at dominant parameters -/

theorem continuous_kpComplexJacquetCharacter :
    Continuous fun x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ =>
      conj ((Langlands.LocalFactor.Archimedean.complexStandardCharacter
        (∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
          if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) : Circle) : ℂ) := by
  refine Complex.continuous_conj.comp
    ((Langlands.LocalFactor.Archimedean.complexStandardCharacter.continuous_complex).comp
      (continuous_finsetSum _ fun p _ => ?_))
  by_cases h : (p.1.2 : ℕ) = p.1.1 + 1
  · simp only [h, ite_true]
    exact continuous_apply p
  · simp only [h, ite_false]
    exact continuous_const

/-- The Jacquet integrand of a function of the principal series of `(k, s)` is integrable when
`s` is dominant: the case `σ = Fin.revPerm`, `g = 1` of the convergence of the intertwining
integrals, times a continuous function of absolute value one. -/
theorem integrable_kpComplexCoordinateJacquetIntegrand_of_dominant
    (hA : KPComplexIntertwiningConvergenceStatement) {k : Fin r → ℤ} {s : Fin r → ℂ}
    (hs : s ∈ kpComplexDominantRegion r) {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) :
    Integrable (kpComplexCoordinateJacquetIntegrand f)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))) := by
  have h := ((hA r k Fin.revPerm).1 s (by rwa [kpComplexIntertwiningRegion_revPerm]) f hf).1 1
  simp only [mul_one] at h
  unfold kpComplexCoordinateJacquetIntegrand
  refine h.bdd_mul (c := 1) continuous_kpComplexJacquetCharacter.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp

theorem kpComplexCoordinateJacquetIntegral_add {f g : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : Integrable (kpComplexCoordinateJacquetIntegrand f)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))))
    (hg : Integrable (kpComplexCoordinateJacquetIntegrand g)
      (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))) :
    kpComplexCoordinateJacquetIntegral (f + g) =
      kpComplexCoordinateJacquetIntegral f + kpComplexCoordinateJacquetIntegral g := by
  unfold kpComplexCoordinateJacquetIntegral
  rw [← integral_add hf hg]
  congr 1
  funext x
  simp only [kpComplexCoordinateJacquetIntegrand, Pi.add_apply, mul_add]

theorem kpComplexCoordinateJacquetIntegral_smul (c : ℂ) (f : Langlands.GeneralLinear r ℂ → ℂ) :
    kpComplexCoordinateJacquetIntegral (c • f) = c * kpComplexCoordinateJacquetIntegral f := by
  unfold kpComplexCoordinateJacquetIntegral
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [kpComplexCoordinateJacquetIntegrand, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Construction of an entire continuation -/

/-- **Existence of an entire continuation.** -/
theorem exists_isKPComplexEntireJacquetContinuation
    (hA : KPComplexIntertwiningConvergenceStatement)
    (hB : KPComplexJacquetEntireContinuationStatement) (k : Fin r → ℤ) :
    ∃ Λ, IsKPComplexEntireJacquetContinuation k Λ := by
  classical
  let V := kpComplexFlatFamilies k
  choose c hc using fun F : V => hB r k F F.2
  have hJ : ∀ (F : V) (s : Fin r → ℂ), s ∈ kpComplexDominantRegion r →
      Integrable (kpComplexCoordinateJacquetIntegrand ((F : (Fin r → ℂ) →
        Langlands.GeneralLinear r ℂ → ℂ) s))
        (kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))) :=
    fun F s hs => integrable_kpComplexCoordinateJacquetIntegrand_of_dominant hA hs (F.2.1 s)
  have hadd : ∀ F G : V, c (F + G) = c F + c G := fun F G =>
    eq_of_differentiable_of_eqOn_dominant (hc (F + G)).1 ((hc F).1.add (hc G).1) fun s hs => by
      rw [(hc (F + G)).2 s hs, Pi.add_apply, (hc F).2 s hs, (hc G).2 s hs, Submodule.coe_add,
        Pi.add_apply, kpComplexCoordinateJacquetIntegral_add (hJ F s hs) (hJ G s hs)]
  have hsmul : ∀ (a : ℂ) (F : V), c (a • F) = a • c F := fun a F =>
    eq_of_differentiable_of_eqOn_dominant (hc (a • F)).1 ((hc F).1.const_smul a) fun s hs => by
      rw [(hc (a • F)).2 s hs, Pi.smul_apply, (hc F).2 s hs, Submodule.coe_smul, Pi.smul_apply,
        kpComplexCoordinateJacquetIntegral_smul, smul_eq_mul]
  let C : (Fin r → ℂ) → V →ₗ[ℂ] ℂ := fun s =>
    { toFun := fun F => c F s
      map_add' := fun F G => by rw [hadd]; rfl
      map_smul' := fun a F => by rw [hsmul]; rfl }
  let ev : (Fin r → ℂ) → V →ₗ[ℂ] (Langlands.GeneralLinear r ℂ → ℂ) :=
    fun s => (LinearMap.proj s).comp V.subtype
  have hinj : ∀ s, LinearMap.ker (ev s) = ⊥ := fun s => by
    rw [LinearMap.ker_eq_bot']
    intro F hF
    have h0 : (F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ) s =
        (0 : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ) s := hF
    exact Subtype.ext (F.2.eq_of_apply_eq (zero_mem V) h0)
  choose L hL using fun s => (ev s).exists_leftInverse_of_injective (hinj s)
  refine ⟨fun s => (C s).comp (L s), fun F hF => ?_⟩
  have key : ∀ s, ((C s).comp (L s)) (F s) = c ⟨F, hF⟩ s := fun s => by
    have hLF : L s (F s) = ⟨F, hF⟩ := LinearMap.congr_fun (hL s) ⟨F, hF⟩
    rw [LinearMap.comp_apply, hLF]
    rfl
  have hfun : (fun s => ((C s).comp (L s)) (F s)) = c ⟨F, hF⟩ := funext key
  exact ⟨hfun ▸ (hc _).1, fun s hs => (key s).trans ((hc _).2 s hs)⟩

/-! ## Entire and meromorphic continuations -/

private theorem isMeromorphicOn_univ_of_differentiable {f : (Fin r → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) f univ := by
  rw [isMeromorphicOn_iff]
  refine ⟨isOpen_univ, dense_univ, hf.differentiableOn, fun s₀ => ?_⟩
  refine ⟨Metric.ball s₀ 1, Metric.isOpen_ball,
    (convex_ball s₀ 1).isConnected (Metric.nonempty_ball.2 one_pos), Metric.mem_ball_self one_pos,
    fun _ => 1, f, differentiableOn_const 1, ⟨s₀, Metric.mem_ball_self one_pos, one_ne_zero⟩,
    hf.differentiableOn, fun s _ => one_mul _⟩

namespace IsKPComplexEntireJacquetContinuation

variable {k : Fin r → ℤ} {Λ Λ' : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}

/-- An entire continuation is a continuation. -/
theorem isKPComplexJacquetContinuation (hΛ : IsKPComplexEntireJacquetContinuation k Λ) :
    IsKPComplexJacquetContinuation k Λ := fun F hF =>
  ⟨univ, isMeromorphicOn_univ_of_differentiable (hΛ F hF).1, fun s _ hs => (hΛ F hF).2 s hs⟩

/-- Two entire continuations agree on the `U(r)`-finite functions. -/
theorem apply_eq (hΛ : IsKPComplexEntireJacquetContinuation k Λ)
    (hΛ' : IsKPComplexEntireJacquetContinuation k Λ') {s : Fin r → ℂ}
    {f : Langlands.GeneralLinear r ℂ → ℂ}
    (hf : f ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k s))
      (unitaryCompact ℂ r)) :
    Λ s f = Λ' s f := by
  have hF := isKPComplexFlatFamily_flatExtension hf
  have h := eq_of_differentiable_of_eqOn_dominant (hΛ _ hF).1 (hΛ' _ hF).1 fun t ht =>
    ((hΛ _ hF).2 t ht).trans ((hΛ' _ hF).2 t ht).symm
  have := congrFun h s
  simpa only [kpComplexFlatExtension_apply_self hf] using this

end IsKPComplexEntireJacquetContinuation

/-- On a flat family, a continuation agrees with an entire continuation on an open dense set. -/
theorem IsKPComplexJacquetContinuation.exists_eq_entire {k : Fin r → ℤ}
    {Λ Λe : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
    (hΛ : IsKPComplexJacquetContinuation k Λ) (hΛe : IsKPComplexEntireJacquetContinuation k Λe)
    {F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ} (hF : IsKPComplexFlatFamily k F) :
    ∃ U : Set (Fin r → ℂ), IsOpen U ∧ Dense U ∧ ∀ s ∈ U, Λ s (F s) = Λe s (F s) := by
  obtain ⟨U, hU, hJ⟩ := hΛ F hF
  have hU' := isMeromorphicOn_iff.mp hU
  refine ⟨U, hU'.1, hU'.2.1, fun s hs => ?_⟩
  exact hU.eq_of_eqOn_isOpen (isMeromorphicOn_univ_of_differentiable (hΛe F hF).1)
    isOpen_kpComplexDominantRegion kpComplexDominantRegion_nonempty
    (fun t ht htU _ => (hJ t htU ht).trans ((hΛe F hF).2 t ht).symm) s hs (mem_univ s)

end Langlands.KazhdanPatterson
