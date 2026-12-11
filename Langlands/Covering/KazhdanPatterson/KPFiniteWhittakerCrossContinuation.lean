import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerGlobalCrossRatio
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerAnalyticHelpers

/-!
# The continued cross ratio of the Eisenstein Whittaker coefficient

Over a totally complex field, let `f` and `f'` be sections of `𝓕₀(ω)` that factor with the same
function `G` on the finite cover and with complex components `F_v(s_v)` and `F'_v(s_v)` taken from
flat families at the complex places. Let `c_v` and `c'_v` be entire functions that agree with the
complex Jacquet integrals of `F_v` and `F'_v` on the open dominant region, and let
`Eis` be a continuation of the Eisenstein series whose Whittaker coefficients at `f` and `f'` are
meromorphic on a common domain `U`. Then on all of `U`

`W(Eis ν f) · ∏_v c'_v(s_v + ν) = W(Eis ν f') · ∏_v c_v(s_v + ν)`.

In the range of absolute convergence, and with every `s_v + ν` dominant, this is the cross ratio
identity of the global unfolding; the identity theorem for meromorphic functions carries it to
`U`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open Langlands.LocalFactor.Archimedean (complexStandardCharacter)
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u w

section Chamber

variable {ι : Type*} [Finite ι] {r : ℕ}

/-- For finitely many parameters `s_v`, some `ν` lies in the range of absolute convergence of
the Eisenstein series for the exponent `l` and moves every `s_v` into the open dominant region:
`ν_i = -M i` for `M` large. -/
theorem exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion
    (l : Fin r → ℝ) (s : ι → Fin r → ℂ) :
    ∃ ν, ν ∈ kpEisensteinConvergenceSet l ∧ ∀ v, s v + ν ∈ kpComplexDominantRegion r := by
  let ν : ℝ → Fin r → ℂ := fun M i => ((-(M * (i.val : ℝ)) : ℝ) : ℂ)
  have hre (M : ℝ) (i : Fin r) : (ν M i).re = -(M * (i.val : ℝ)) := Complex.ofReal_re _
  have key (a : ℝ) (i j : Fin r) (hij : i < j) :
      ∀ᶠ M in atTop, a < (ν M i).re - (ν M j).re := by
    have hji : (1 : ℝ) ≤ (j.val : ℝ) - i.val := by
      have h1 : i.val + 1 ≤ j.val := hij
      have h2 : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    filter_upwards [eventually_ge_atTop (|a| + 1)] with M hM
    rw [hre, hre]
    have hM0 : 0 ≤ M := le_trans (by positivity) hM
    have h3 : M ≤ M * ((j.val : ℝ) - i.val) := le_mul_of_one_le_right hM0 hji
    nlinarith [le_abs_self a]
  have h1 : ∀ᶠ M in atTop, ∀ i j : Fin r, j.val = i.val + 1 →
      1 < l i + (ν M i).re - (l j + (ν M j).re) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : j.val = i.val + 1
    · filter_upwards [key (1 - (l i - l j)) i j (Fin.lt_def.mpr (by omega))]
        with M hM _
      linarith
    · exact Eventually.of_forall fun M h => absurd h hij
  have h2 : ∀ᶠ M in atTop, ∀ v, ∀ i j : Fin r, i < j →
      0 < (s v i + ν M i - (s v j + ν M j)).re := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · filter_upwards [key (-(s v i - s v j).re) i j hij] with M hM _
      simp only [Complex.sub_re, Complex.add_re] at hM ⊢
      linarith
    · exact Eventually.of_forall fun M h => absurd h hij
  obtain ⟨M, hM1, hM2⟩ := (h1.and h2).exists
  exact ⟨ν M, hM1, fun v => hM2 v⟩

/-- The parameters in the range of absolute convergence that move every `s_v` into the open
dominant region form an open set. -/
theorem isOpen_kpEisensteinConvergenceSet_inter_dominant (l : Fin r → ℝ) (s : ι → Fin r → ℂ) :
    IsOpen (kpEisensteinConvergenceSet l ∩
      {ν | ∀ v, s v + ν ∈ kpComplexDominantRegion r}) := by
  refine (isOpen_kpEisensteinConvergenceSet l).inter ?_
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun v =>
    (isOpen_kpComplexDominantRegion r).preimage (continuous_const.add continuous_id)

end Chamber

section Cross

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "Place" => NumberField.InfinitePlace K

omit [IsTotallyComplex K] in
/-- The product over the complex places of entire functions of `s_v + ν` is entire. -/
theorem differentiable_prod_comp_add {C : Place → (Fin r → ℂ) → ℂ}
    (hC : ∀ v, Differentiable ℂ (C v)) (s : Place → Fin r → ℂ) :
    Differentiable ℂ (fun ν : Fin r → ℂ => ∏ v, C v (s v + ν)) :=
  differentiable_finset_prod_fun fun v _ =>
    (hC v).comp ((differentiable_const _).add differentiable_id)

/-- **The continued cross ratio.** For sections `f, f' ∈ 𝓕₀(ω)` factoring with the same finite
part `G` and complex components `F_v(s_v)`, `F'_v(s_v)` from flat families, entire functions
`c_v`, `c'_v` equal to the complex Jacquet integrals of `F_v`, `F'_v` on the open dominant
region, a continuation `Eis` of the Eisenstein series for which `ν ↦ W(Eis ν f)` and
`ν ↦ W(Eis ν f')` are meromorphic on `U`, and a nontrivial character `ψ` of `𝔸_K / K` that is
standard at the complex places: for every `ν ∈ U`,
`W(Eis ν f) · ∏_v c'_v(s_v + ν) = W(Eis ν f') · ∏_v c_v(s_v + ν)`. -/
theorem kpEisensteinWhittaker_mul_prod_entire_comm [Finite A]
    [CompactSpace (AdeleQuotient K)] (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hEis : ∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1)
    (hψC : ∀ (v : Place) (x : InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex v) x))
    {f f' : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hf' : f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hW : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => letI := D.adelicTopology;
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (Eis ν f) 1) U)
    (hW' : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => letI := D.adelicTopology;
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (Eis ν f') 1) U)
    {G : kpFiniteAdelicCover D → ℂ} {k k' : Place → Fin r → ℤ}
    {Fl Fl' : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hFl : ∀ v, IsKPComplexFlatFamily (k v) (Fl v))
    (hFl' : ∀ v, IsKPComplexFlatFamily (k' v) (Fl' v)) (s : Place → Fin r → ℂ)
    (hfac : IsKPComplexSectionFactorization D j f G fun v => Fl v (s v))
    (hfac' : IsKPComplexSectionFactorization D j f' G fun v => Fl' v (s v))
    {C C' : Place → (Fin r → ℂ) → ℂ}
    (hC : ∀ v, Differentiable ℂ (C v)) (hC' : ∀ v, Differentiable ℂ (C' v))
    (hCJ : ∀ v, ∀ t ∈ kpComplexDominantRegion r,
      C v t = kpComplexCoordinateJacquetIntegral (Fl v t))
    (hCJ' : ∀ v, ∀ t ∈ kpComplexDominantRegion r,
      C' v t = kpComplexCoordinateJacquetIntegral (Fl' v t)) :
    ∀ ν ∈ U,
      (letI := D.adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f) 1) * ∏ v, C' v (s v + ν) =
      (letI := D.adelicTopology;
        borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f') 1) * ∏ v, C v (s v + ν) := by
  let := D.adelicTopology
  have hE (C : Place → (Fin r → ℂ) → ℂ) (hC : ∀ v, Differentiable ℂ (C v)) :
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν : Fin r → ℂ => ∏ v, C v (s v + ν)) univ :=
    isMeromorphicOn_of_eqOn_div (g := fun _ => 1) isOpen_univ dense_univ
      (differentiable_const 1) (differentiable_prod_comp_add hC s)
      (fun _ _ => one_ne_zero) (fun _ _ => (div_one _).symm)
  have hm₁ := hW.mul (hE C' hC')
  have hm₂ := hW'.mul (hE C hC)
  rw [inter_univ] at hm₁ hm₂
  obtain ⟨ν₀, hν₀, hν₀s⟩ := exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion l s
  intro ν hν
  refine hm₁.eq_of_eqOn_isOpen hm₂ (isOpen_kpEisensteinConvergenceSet_inter_dominant l s)
    ⟨ν₀, hν₀, hν₀s⟩ (fun μ hμ _ _ => ?_) ν hν hν
  obtain ⟨hμc, hμs⟩ := hμ
  have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f
  have hF' := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f'
  have hGCR := kpBorelWhittakerCoefficient_mul_prod_jacquet_comm c hOpen hπ hA σ hσ hω hl hsec
    hf hf' hFl hFl' s hfac hfac' hF hF' hμc ψ hψ hψK hψ1 hψC
  have h1 : ∏ v, C' v (s v + μ) = ∏ v, kpComplexCoordinateJacquetIntegral (Fl' v (s v + μ)) :=
    Finset.prod_congr rfl fun v _ => hCJ' v _ (hμs v)
  have h2 : ∏ v, C v (s v + μ) = ∏ v, kpComplexCoordinateJacquetIntegral (Fl v (s v + μ)) :=
    Finset.prod_congr rfl fun v _ => hCJ v _ (hμs v)
  simp only [Pi.mul_apply]
  rw [hEis μ hμc f hf _ hF, hEis μ hμc f' hf' _ hF', h1, h2]
  exact hGCR

end Cross

end Langlands.KazhdanPatterson
