import Langlands.Global.ArchimedeanCenterConjugationTrivial
import Langlands.Global.ArchimedeanExponentialFamily
import Langlands.Covering.KazhdanPatterson.KPEisensteinCenterFinite
import Langlands.Covering.KazhdanPatterson.KPEisensteinHeightShiftSections
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPEisensteinGenericInjectivity
import Langlands.Covering.KazhdanPatterson.KPEisensteinRootTwist
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw

/-!
# The infinitesimal character of flat Kazhdan–Patterson sections

The flat deformation `ν ↦ f_ν` of a Kazhdan–Patterson inducing section `f` for the character
`ω` is an inducing section for the twisted character `ω_ν`. The center of the archimedean
enveloping algebra acts on each space of inducing sections by scalars, since evaluation at the
identity is a common eigenfunctional and the full archimedean group fixes the center. The scalar
by which a central element acts on `f_ν` is an entire function `χ(ν)`: on archimedean slices
`f_ν = exp(∑ⱼ νⱼ log ‖tⱼ‖) f`, whose derivatives are entire in `ν`. Where the twisted exponent
`λ + Re ν` minus `ρ` (the half sum of the positive roots) lies in the open dominant chamber, that
is, consecutive differences of `λ + Re ν` exceed `1` (`IsKPEisensteinDominant`), the action
passes through the absolutely convergent Eisenstein series, so
the series of `f_ν` is an eigenfunction with the same eigenvalue `χ(ν)`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

open Filter NumberField
open scoped NNReal Manifold Matrix.Norms.Operator Topology

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global PrimitiveAdelicHeight
open scoped Classical ContDiff

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

set_option synthInstance.maxSize 256 in
/-- The logarithms `x ↦ log ‖tⱼ(a x)‖` of the Iwasawa norms of the right translates of `a` by
archimedean elements, as smooth functions on the archimedean group. -/
def iwasawaLogHeight (a : AdelicGL K r) (j : Fin r) : ArchimedeanGL.SmoothFunctions K r :=
  ⟨fun x => ((Real.log (((iwasawaNorm K r j (a * AdelicGL.ofInfinite K r x) : ℝ≥0ˣ) : ℝ≥0) :
      ℝ) : ℝ) : ℂ), by
    have h₀ := log_iwasawaNorm_pair_mem_smoothFunctions (K := K) (AdelicGL.finite K r a) j
    let c := AdelicGL.infinite K r a
    have hfun : (fun x => ((Real.log (((iwasawaNorm K r j (a * AdelicGL.ofInfinite K r x) :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℝ) : ℂ)) = fun x => ((Real.log (((iwasawaNorm K r j
          (AdelicGL.pair K r (c * x) (AdelicGL.finite K r a)) : ℝ≥0ˣ) : ℝ≥0) : ℝ) : ℝ) : ℂ) := by
      funext x
      rw [adelicGL_mul_ofInfinite_eq_pair]
    rw [hfun]
    change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ℂ) ∞
      (fun x : ArchimedeanGL K r => ((Real.log (((iwasawaNorm K r j (AdelicGL.pair K r
        (c * (archimedeanGLCoordinates K r).symm x) (AdelicGL.finite K r a)) : ℝ≥0ˣ) : ℝ≥0) :
          ℝ) : ℝ) : ℂ))
    have hg : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K r) 𝓘(ℝ, ArchimedeanMatrix K r) ∞
        (fun x : ArchimedeanGL K r => archimedeanGLCoordinates K r c * x) :=
      contMDiff_const.mul contMDiff_id
    simpa only [Function.comp_def, map_mul, ContinuousMulEquiv.symm_apply_apply] using
      h₀.comp hg⟩

theorem iwasawaLogHeight_apply (a : AdelicGL K r) (j : Fin r) (x : InfiniteAdelicGL K r) :
    (iwasawaLogHeight a j).val x =
      ((Real.log (((iwasawaNorm K r j (a * AdelicGL.ofInfinite K r x) : ℝ≥0ˣ) : ℝ≥0) :
        ℝ) : ℝ) : ℂ) := rfl

variable {E : Type v} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}

/-- On an archimedean slice the flat deformation is `exp(∑ⱼ νⱼ log ‖tⱼ‖)` times the slice of
the initial function. -/
theorem isArchimedeanSlice_flatBorelFamily {f : E → ℂ} {e : E}
    {k : ArchimedeanGL.SmoothFunctions K r} (hk : IsArchimedeanSlice p f e k.val)
    (ν : Fin r → ℂ) :
    IsArchimedeanSlice p (flatBorelFamily p f ν) e
      (ArchimedeanGL.expMul (iwasawaLogHeight (p e)) ν k).val := by
  filter_upwards [hk] with y hy x hx
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, hy x hx, ArchimedeanGL.expMul_apply,
    map_mul, hx, borelIwasawaHeightCharacter]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iwasawaLogHeight_apply, mul_comm]

/-- Each member of the flat family through a continuous function is continuous. -/
theorem continuous_flatBorelFamily_apply (hp : Continuous p) {f : E → ℂ} (hf : Continuous f)
    (ν : Fin r → ℂ) : Continuous (flatBorelFamily p f ν) := by
  let family (z : (Fin r → ℂ) × E) := flatBorelFamily p f z.1 z.2
  have hfamily : Continuous family := continuous_flatBorelFamily hp hf
  have hν : Continuous (fun y : E => (ν, y)) := continuous_const.prodMk continuous_id
  have heq : flatBorelFamily p f ν = family ∘ fun y => (ν, y) := rfl
  rw [heq]
  exact hfamily.comp hν

/-- Flat deformation preserves archimedean smoothness. -/
theorem IsArchimedeanSmooth.flatBorelFamily {f : E → ℂ} (hf : IsArchimedeanSmooth p f)
    (ν : Fin r → ℂ) : IsArchimedeanSmooth p (flatBorelFamily p f ν) := by
  intro e
  obtain ⟨k, hk⟩ := hf e
  exact ⟨_, isArchimedeanSlice_flatBorelFamily hk ν⟩

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme.GeneralLinear
open NormalizedTwoCocycle.Extension (projection)
open ArchimedeanGL (EnvelopingCenter centerInclusion)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ

/-- The flat deformation of an inducing section for `ω` is an inducing section for the twisted
character `ω_ν`. -/
theorem flatBorelFamily_mem_kpEisensteinSections {ω : kpPowerCenterPreimage D c →* ℂˣ}
    {f : E → ℂ} (hf : f ∈ S ω) (ν : Fin r → ℂ) :
    flatBorelFamily p f ν ∈ S (kpEisensteinTwist D c ν ω) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨hind, hrat⟩ := Submodule.mem_inf.mp hf
  obtain ⟨hcont, hsm, hlevel, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω f).mp hind
  refine Submodule.mem_inf.mpr ⟨(mem_borelInducedFunctions p U _ _ _ _).mpr
    ⟨continuous_flatBorelFamily_apply hp hcont ν, hsm.flatBorelFamily ν,
      hlevel.flatBorelFamily hp ν, ?_, ?_⟩,
    flatBorelFamily_mem_rationalTorusInvariantFunctions U hrat ν⟩
  · intro m g
    exact kpFlatBorelFamily_covariance D c σ hOpen hπ hA hσ hf ν m g
  intro a b h x g
  have hx : p (U.lift h x) ∈ upperUnipotent r (Adeles K) := by
    have hpx : p (U.lift h x) = blockUnipotent h (Multiplicative.toAdd x) :=
      U.isUnipotentLift h (Multiplicative.toAdd x)
    rw [hpx]
    exact blockUnipotent_mem_upperUnipotent h _
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p g)
  have ht' : IsBorelIwasawaDiagonal (p (U.lift h x * g)) t := by
    rw [map_mul]
    simpa only [one_mul] using ht.mul_left (s := 1) hx.1 (fun i => by simpa using hx.2 i)
  rw [isFlatBorelFamily_flatBorelFamily p f _ _ _ ht',
    isFlatBorelFamily_flatBorelFamily p f _ _ _ ht, hunip h x g]

/-- Each element of the archimedean enveloping center acts on the space of inducing sections of
one character by a scalar. -/
theorem kpEisensteinSections_centerInclusion_eq_smul (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (z : EnvelopingCenter K r) :
    letI := D.adelicTopology
    ∃ a : ℂ, ∀ f ∈ S ω, envelopingDerivative p (centerInclusion K r z) f = a • f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨a, ha⟩ := kpEisensteinSections_centerEvaluation D σ c hOpen hπ hA hσ ω z
  refine ⟨a, fun f hf => funext fun e => ?_⟩
  have hsm : IsArchimedeanSmooth p f :=
    ((mem_borelInducedFunctions p _ _ _ ω f).mp (Submodule.mem_inf.mp hf).1).2.1
  have hcov := envelopingDerivative_comp_mul_right
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) hsm (centerInclusion K r z) e 1
  rw [ArchimedeanGL.envelopingConjugation_centerInclusion, one_mul] at hcov
  rw [Pi.smul_apply, smul_eq_mul, ← hcov]
  simpa only [one_mul] using
    ha _ (kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf e)

/-- **Entire infinitesimal character of flat sections.** For each central element `z` there is
an entire function `χ` such that `z` acts on the flat deformation `f_ν` of every inducing section
for `ω` by the scalar `χ(ν)`. -/
theorem exists_differentiable_flatBorelFamily_centerInclusion
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (z : EnvelopingCenter K r) :
    letI := D.adelicTopology
    ∃ χ : (Fin r → ℂ) → ℂ, Differentiable ℂ χ ∧ ∀ f ∈ S ω, ∀ ν : Fin r → ℂ,
      envelopingDerivative p (centerInclusion K r z) (flatBorelFamily p f ν) =
        χ ν • flatBorelFamily p f ν := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
  choose a ha using fun ν : Fin r → ℂ =>
    kpEisensteinSections_centerInclusion_eq_smul D c hOpen hπ hA σ hσ
      (kpEisensteinTwist D c ν ω) z
  by_cases h0 : ∃ f₀ ∈ S ω, f₀ 1 ≠ 0
  · obtain ⟨f₀, hf₀, h1⟩ := h0
    have hsm : IsArchimedeanSmooth p f₀ :=
      ((mem_borelInducedFunctions p _ _ _ ω f₀).mp (Submodule.mem_inf.mp hf₀).1).2.1
    obtain ⟨k, hk⟩ := hsm 1
    let Λ := iwasawaLogHeight (p 1)
    let N : (Fin r → ℂ) → ℂ := fun ν =>
      (ArchimedeanGL.envelopingAction K r (centerInclusion K r z)
        (ArchimedeanGL.expMul Λ ν k)).val 1
    have hN : Differentiable ℂ N :=
      ArchimedeanGL.differentiable_envelopingAction_expMul Λ _ k 1
    have hd : Differentiable ℂ (fun ν => flatBorelFamily p f₀ ν 1) := by
      simp_rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, borelIwasawaHeightCharacter]
      exact (Complex.differentiable_exp.comp
        (Differentiable.fun_sum fun i _ => (differentiable_apply i).const_mul _)).mul_const _
    have hne (ν : Fin r → ℂ) : flatBorelFamily p f₀ ν 1 ≠ 0 := by
      rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, borelIwasawaHeightCharacter]
      exact mul_ne_zero (Complex.exp_ne_zero _) h1
    have haν (ν : Fin r → ℂ) : a ν = N ν / flatBorelFamily p f₀ ν 1 := by
      have h := congrFun (ha ν _ (flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ
        hf₀ ν)) 1
      rw [envelopingDerivative_eq_of_slice hp _ (isArchimedeanSlice_flatBorelFamily hk ν),
        Pi.smul_apply, smul_eq_mul] at h
      exact (eq_div_of_mul_eq (hne ν) h.symm)
    refine ⟨fun ν => N ν / flatBorelFamily p f₀ ν 1, ?_, fun f hf ν => ?_⟩
    · simp_rw [div_eq_mul_inv]
      exact hN.mul (hd.inv hne)
    rw [ha ν _ (flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν), haν]
  · push Not at h0
    refine ⟨0, differentiable_const 0, fun f hf ν => ?_⟩
    have hf0 : f = 0 := funext fun e => by
      simpa only [one_mul, Pi.zero_apply] using
        h0 _ (kpEisensteinSections_comp_mul_right D c hOpen hπ hA σ hσ hf e)
    have hF : flatBorelFamily p f ν = 0 := by
      funext g
      simp [hf0, flatBorelFamily]
    rw [hF, envelopingDerivative_zero hp, smul_zero]

/-- **The infinitesimal character in the shifted dominant chamber.** For each central element
`z` there is an entire function `χ` such that `z` acts by `χ(ν)` on the flat deformation `f_ν` of
every inducing section for `ω`, and, whenever `l + Re ν − ρ` lies in the open dominant Weyl
chamber (`ρ` the half sum of the positive roots; equivalently consecutive differences of
`l + Re ν` exceed `1`, `IsKPEisensteinDominant`), on the Kazhdan–Patterson Eisenstein series of
`f_ν`. -/
theorem exists_differentiable_kpEisensteinSeries_centerInclusion
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (z : EnvelopingCenter K r) :
    letI := D.adelicTopology
    ∃ χ : (Fin r → ℂ) → ℂ, Differentiable ℂ χ ∧
      (∀ f ∈ S ω, ∀ ν : Fin r → ℂ,
        envelopingDerivative p (centerInclusion K r z) (flatBorelFamily p f ν) =
          χ ν • flatBorelFamily p f ν) ∧
      ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) → ∀ f ∈ S ω,
        envelopingDerivative p (centerInclusion K r z)
            (kpEisensteinSeries D σ (flatBorelFamily p f ν)) =
          χ ν • kpEisensteinSeries D σ (flatBorelFamily p f ν) := by
  let := D.adelicTopology
  obtain ⟨χ, hχ, hflat⟩ :=
    exists_differentiable_flatBorelFamily_centerInclusion D c hOpen hπ hA σ hσ ω z
  refine ⟨χ, hχ, hflat, fun ν hdom f hf => ?_⟩
  have hmem := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hlaw := kpEisensteinSeries_hasDifferentialLaw D σ c hOpen hπ hA hσ
    (IsKPEisensteinCharacter.twist D c hOpen hπ hσ hω ν)
    (IsKPEisensteinExponent.twist D c hl ν) hdom hmem
  rw [hlaw.2, hflat f hf ν]
  funext e
  change (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
    χ ν * flatBorelFamily p f ν (σ (Quotient.out q) * e)) =
      χ ν * ∑' q : RationalParabolicCosets K (BlockShape.singletons r),
        flatBorelFamily p f ν (σ (Quotient.out q) * e)
  exact tsum_mul_left

end Langlands.KazhdanPatterson
