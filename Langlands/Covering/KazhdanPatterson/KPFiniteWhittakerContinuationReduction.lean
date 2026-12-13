import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerCrossContinuation
import Langlands.Covering.KazhdanPatterson.KPComplexRootCharacterExponent
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetEntireContinuationProof
import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet
import Langlands.Global.EisensteinGenericInjectivity.MeromorphicDet
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-!
# Corollary II.2.4 of Kazhdan and Patterson from Theorem II.2.3

The continuation, the singularities and the residue of the finite Whittaker coefficient of the
Eisenstein series on the cover of `GL_r(𝔸_K)` over a totally complex field
(`KPFiniteWhittakerContinuationProperties`) follow from the first and third assertions of
Theorem II.2.3 (`KPEisensteinWhittakerContinuationProperties`).

Fix the finite part `G` of the sections. For a reference tuple `F⁰` of flat families whose
continued Jacquet integrals do not vanish at one parameter, with a section `f⁰` factoring through
`G` and `F⁰`, the function

`Φ(ν) = π^{N} · ∏_{i<j} Λ_{ij}(1 + n(ν_i - ν_j)) · W(Eis ν f⁰) / ∏_v N_v(s_v + ν) Jac(F⁰_v(s_v + ν))`

represents `Γ^n_∞ Ψ_f`, where `N_v` is the normalizing factor
`Γ^n_ℂ(ω_v)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_{v,α})`. The cross ratio identity
`W(Eis ν f) · ∏_v c'_v(s_v + ν) = W(Eis ν f') · ∏_v c_v(s_v + ν)` on the domain `U` of the
continued Eisenstein series, for entire continuations `c_v`, `c'_v` of the complex Jacquet
integrals, makes the representation independent of the reference section.

* The factorization with the normalized complex Jacquet integrals holds on a dense open set,
  where the continuation `J_v` agrees with the entire continuation by the identity theorem.
* Near a parameter `ν₀` in the closed positive chamber off the root hyperplanes, a second
  reference family whose continued Jacquet integrals do not vanish at `s_v + ν₀` exhibits `Φ` as
  `π^{N} · h · ∏_v Γ^n_ℂ · ∏_v L-product⁻¹ / ∏_v Jac`, with `h` the holomorphic function of
  Theorem II.2.3; `Γ^n_ℂ` is holomorphic at `s_v + ν₀` because `Re(s_{v,i} - s_{v,j}) = l_i - l_j`.
* At an exceptional character, `n(s_{v,i} - s_{v,j}) = j - i` and the angular weights are equal,
  so the normalizing factors and the reciprocal Tate factors at `ν = 0` are positive; the limit of
  Theorem II.2.3 then gives the residue, with a constant that is the same for all sections.
-/

noncomputable section

set_option autoImplicit false

open Filter Set NumberField Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open Langlands.LocalFactor.Archimedean
open scoped Manifold Topology ComplexOrder

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Generic

variable {r : ℕ}

/-- An entire function is meromorphic with domain of holomorphy the whole space. -/
theorem isMeromorphicOn_univ_of_differentiable_entire {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → ℂ} (hf : Differentiable ℂ f) :
    IsMeromorphicOn 𝓘(ℂ, E) f univ :=
  isMeromorphicOn_of_eqOn_div (g := fun _ => 1) isOpen_univ dense_univ (differentiable_const 1)
    hf (fun _ _ => one_ne_zero) (fun _ _ => (div_one _).symm)

/-- The parameters `ν` with `s_v + ν ∈ R_v` for finitely many `v` form an open set when every
`R_v` is open. -/
theorem isOpen_setOf_forall_add_mem {ι : Type*} [Finite ι] (s : ι → Fin r → ℂ)
    {R : ι → Set (Fin r → ℂ)} (hR : ∀ v, IsOpen (R v)) :
    IsOpen {ν | ∀ v, s v + ν ∈ R v} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun v => (hR v).preimage (continuous_const.add continuous_id)

/-- The parameters `ν` with `s_v + ν ∈ R_v` for finitely many `v` form a dense set when every
`R_v` is open and dense. -/
theorem dense_setOf_forall_add_mem {ι : Type*} [Finite ι] (s : ι → Fin r → ℂ)
    {R : ι → Set (Fin r → ℂ)} (hR : ∀ v, IsOpen (R v)) (hRd : ∀ v, Dense (R v)) :
    Dense {ν | ∀ v, s v + ν ∈ R v} := by
  rw [ofPred_forall]
  exact dense_iInter_of_isOpen (fun v => (hR v).preimage (continuous_const.add continuous_id))
    fun v => (hRd v).preimage (isOpenMap_add_left (s v))

/-- The product over the positive roots of a family of meromorphic functions of one variable,
evaluated at the affine forms `b + n(ν_i - ν_j)`, is meromorphic on every open dense set of
parameters at which all the factors are analytic. -/
theorem isMeromorphicOn_prod_roots_affine {n : ℕ} [NeZero n] {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ) (b : ℂ) {R : Set (Fin r → ℂ)}
    (hRo : IsOpen R) (hRd : Dense R)
    (hR : ∀ ν ∈ R, ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (b + n * (ν i - ν j))) :
    IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
      (fun ν => ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        Λ p.1 p.2 (b + n * (ν p.1 - ν p.2))) R := by
  have h := Langlands.Global.EisensteinGenericInjectivity.isMeromorphicOn_prod
    (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2))
    (a := fun p ν => Λ p.1 p.2 (b + n * (ν p.1 - ν p.2))) hRo hRd fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).2
      let ℓ : (Fin r → ℂ) →L[ℂ] ℂ :=
        (n : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.1 -
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) p.2)
      have hℓ : ∀ ν, ℓ ν = n * (ν p.1 - ν p.2) := fun ν => by simp [ℓ]
      have hne : ∃ x, ℓ x ≠ 0 := ⟨Pi.single p.1 1, by
        rw [hℓ]
        simp [hp'.ne', NeZero.ne n]⟩
      exact IsMeromorphicOn.congr_mono
        (isMeromorphicOn_comp_affine (hΛ p.1 p.2 hp') ℓ hne b hRo hRd fun x hx => by
          rw [hℓ]; exact hR x hx p.1 p.2 hp') hRo hRd subset_rfl fun ν _ => by simp only [hℓ]
  exact IsMeromorphicOn.congr_mono h hRo hRd subset_rfl fun ν _ => by
    simp only [Finset.prod_apply]

/-- A parameter with `n(t_i - t_j) = j - i` for `i < j` lies in the open dominant region. -/
theorem mem_kpComplexDominantRegion_of_mul_sub_eq {n : ℕ} (hn : 0 < n) {t : Fin r → ℂ}
    (ht : ∀ i j : Fin r, i < j → (n : ℂ) * (t i - t j) = (j.val : ℂ) - i.val) :
    t ∈ kpComplexDominantRegion r := by
  intro i j hij
  have h := congrArg Complex.re (ht i j hij)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.sub_re] at h
  rw [Complex.sub_re]
  have hij' : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hle
  have hle' := not_lt.mp hle
  nlinarith

/-- At a root `i < j` with equal angular weights and `n(t_i - t_j) = j - i`, the reciprocal of
the Tate factor `Γ_ℂ(z + n(t_i - t_j) + |n(k_i - k_j)|/2)` at `z = 0` is a positive real
number. -/
theorem gammaComplex_denominator_exceptional_pos {n : ℕ} {k : Fin r → ℤ} {t : Fin r → ℂ}
    {i j : Fin r} (hij : i < j) (hk : k i = k j)
    (ht : (n : ℂ) * (t i - t j) = (j.val : ℂ) - i.val) {z : ℂ} (hz : z = 0) :
    0 < gammaComplex.denominator
      (z + (n : ℂ) * (t i - t j) + (((n : ℤ) * (k i - k j)).natAbs : ℂ) / 2) := by
  have hij' : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  refine gammaComplex_denominator_pos (x := (j.val : ℝ) - i.val) (by linarith) ?_
  rw [hz, ht, hk, sub_self, mul_zero, Int.natAbs_zero]
  push_cast
  ring

/-- A flat family whose complex Jacquet integral is entire and does not vanish at `s₀`. -/
theorem exists_isKPComplexFlatFamily_jacquetIntegral_ne_zero (k : Fin r → ℤ)
    (s₀ : Fin r → ℂ) :
    ∃ F : (Fin r → ℂ) → GeneralLinear r ℂ → ℂ, IsKPComplexFlatFamily k F ∧
      (Differentiable ℂ fun t => kpComplexCoordinateJacquetIntegral (F t)) ∧
      kpComplexCoordinateJacquetIntegral (F s₀) ≠ 0 := by
  obtain ⟨ε, φ, hε, hφ, hd, h0⟩ := KPComplexOpenCell.exists_jacquetIntegral_ne_zero k s₀
  exact ⟨_, KPComplexOpenCell.isKPComplexFlatFamily_openCellSection k hε hφ, hd, h0⟩

end Generic

section Reduction

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]

local notation "Place" => NumberField.InfinitePlace K

open Langlands.Automorphic
open scoped NNReal

local notation "Parameters" => (Fin r → ℂ)
local notation "ComplexFunctions" => (Langlands.GeneralLinear r ℂ → ℂ)

/-- The two Whittaker assertions of II.2.3 tested throughout on the submodules `S ω`. -/
def KPEisensteinWhittakerOnSections
  {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)
  (S : (kpPowerCenterPreimage D c →* ℂˣ) → Submodule ℂ (D.cocycle.Extension → ℂ)) : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ S ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ S ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∀ f ∈ S ω,
      (IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
          (fun ν => letI := D.adelicTopology;
            borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
              (Eis ν f) 1) U ∧
        ∀ ν₀ : Fin r → ℂ,
          (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
          (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
            ((χ i j).onIdeles x : ℂ) *
                (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ ((n : ℂ) * (ν₀ i - ν₀ j)) =
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
          ∃ W ∈ 𝓝 ν₀, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
            ∀ ν ∈ W ∩ U,
              (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))) →
              (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                  Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
                (letI := D.adelicTopology;
                  borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
                    (Eis ν f) 1) = h ν) ∧
      (IsKPAdelicExceptionalCharacter D c ω →
        ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
          IsKPExceptionalResidue D (S ω) Λ Eis U θ →
        ∃ a : ℝ, 0 < a ∧
          Tendsto
            (fun ν : Fin r → ℂ =>
              ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
            (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
              AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧
                AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
            (𝓝 (a : ℂ)) ∧
          Tendsto
            (fun ν : Fin r → ℂ =>
              (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                  Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ *
                ((∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
                    Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
                  (letI := D.adelicTopology;
                    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                      ψ (Eis ν f) 1)))
            (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
              AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧
                AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
            (𝓝 ((a : ℂ) *
              (letI := D.adelicTopology;
                borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
                  (θ f) 1))))

/-- The assertions of II.2.4 with adelic section spaces `S ω` and local family tests `P k`.
The same test is used for the supplied continuation, extension of the finite section and
factorization of the normalized coefficient. -/
def KPFiniteWhittakerOnSections
  {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)
  (S : (kpPowerCenterPreimage D c →* ℂˣ) → Submodule ℂ (D.cocycle.Extension → ℂ))
  (P : (Fin r → ℤ) → ((Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ)) → Prop)
  (j : KPComplexPlaceLiftFamily D) : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    let sections := S ω
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : (Fin r → ℂ), IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ sections, ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ sections, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, (Fin r → ℂ)) (fun ν => Eis ν f g) U) →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
      (∀ (v : NumberField.InfinitePlace K) (x : Langlands.Global.InfiniteCompletion K v),
        ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
          complexStandardCharacter
            (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (IsTotallyComplex.isComplex v) x)) →
    ∀ (k : NumberField.InfinitePlace K → Fin r → ℤ) (s : NumberField.InfinitePlace K → (Fin r → ℂ)),
      (∀ i j : Fin r, i < j →
        ∀ (v : NumberField.InfinitePlace K) (z : (Langlands.Global.InfiniteCompletion K v)ˣ),
          ((χ i j).infiniteComponent v z : ℂ) =
            kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
              (Units.mapEquiv
                (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
                  (IsTotallyComplex.isComplex v)).toMulEquiv z)) →
    ∀ J : NumberField.InfinitePlace K → (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ,
      (∀ v, ∀ F : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ), P (k v) F →
        ∃ R : Set (Fin r → ℂ),
          IsMeromorphicOn 𝓘(ℂ, (Fin r → ℂ)) (fun t => J v t (F t)) R ∧
          ∀ t ∈ R, t ∈ kpComplexDominantRegion r → J v t (F t) = kpComplexCoordinateJacquetIntegral (F t)) →
    let roots := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    let W (f : D.cocycle.Extension → ℂ) := letI := D.adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ f 1
    let shift (ν : (Fin r → ℂ)) (i j : Fin r) := (n : ℂ) * (ν i - ν j)
    ∃ a : ℝ, 0 < a ∧ ∀ G : kpFiniteAdelicCover D → ℂ,
      let factors (F : NumberField.InfinitePlace K → (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ))
          (f : D.cocycle.Extension → ℂ) :=
        f ∈ sections ∧ IsKPComplexSectionFactorization D j f G (fun v => F v (s v))
      (∀ F : NumberField.InfinitePlace K → (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ), (∀ v, P (k v) (F v)) →
        ∃ f, factors F f) →
      ∃ (Φ : (Fin r → ℂ) → ℂ) (V : Set (Fin r → ℂ)),
        IsMeromorphicOn 𝓘(ℂ, (Fin r → ℂ)) Φ V ∧ V ⊆ U ∧
        (∀ ν ∈ V, ∀ i j : Fin r, i < j →
          AnalyticAt ℂ (Λ i j) (shift ν i j) ∧ AnalyticAt ℂ (Λ i j) (1 + shift ν i j)) ∧
        (∀ ν₀ : (Fin r → ℂ),
          (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
          (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
            ((χ i j).onIdeles x : ℂ) *
                (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ shift ν₀ i j =
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
          ∃ T ∈ 𝓝 ν₀, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h T ∧ Set.EqOn Φ h (T ∩ V)) ∧
        ∀ (F : NumberField.InfinitePlace K → (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ))
          (f : D.cocycle.Extension → ℂ),
          (∀ v, P (k v) (F v)) → factors F f →
          let archimedean (ν : (Fin r → ℂ)) :=
            ∏ v : NumberField.InfinitePlace K, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) *
              J v (s v + ν) (F v (s v + ν))
          (∃ V' : Set (Fin r → ℂ), V' ⊆ V ∧ IsMeromorphicOn 𝓘(ℂ, (Fin r → ℂ)) archimedean V' ∧
            ∀ ν ∈ V', Φ ν * archimedean ν =
              (Real.pi : ℂ) ^ (Fintype.card (NumberField.InfinitePlace K) * roots.card) *
                (∏ p ∈ roots, Λ p.1 p.2 (1 + shift ν p.1 p.2)) * W (Eis ν f)) ∧
          (IsKPAdelicExceptionalCharacter D c ω →
            ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
              IsKPExceptionalResidue D sections Λ Eis U θ →
            Tendsto
              (fun ν : (Fin r → ℂ) =>
                Φ ν * (∏ p ∈ roots,
                  kpFiniteRootLFunction n k s p.1 p.2 (Λ p.1 p.2) (shift ν p.1 p.2))⁻¹ *
                ∏ v : NumberField.InfinitePlace K, kpComplexCoordinateJacquetIntegral (F v (s v)))
              (𝓝[V] 0) (𝓝 ((a : ℂ) * W (θ f))))

/-- The reduction works on subspaces of inducing sections as long as every admissible local
family is flat and the continued Jacquet value at any given parameter is nonzero for some
admissible family. -/
theorem kpFiniteWhittakerOnSections_of_eisensteinWhittakerOnSections
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ)
    (T : (kpPowerCenterPreimage D c →* ℂˣ) → Submodule ℂ (D.cocycle.Extension → ℂ))
    (hT : ∀ ω, T ω ≤ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (P : (Fin r → ℤ) → (Parameters → ComplexFunctions) → Prop)
    (hP : ∀ k F, P k F → IsKPComplexFlatFamily k F)
    (hRef : ∀ k t, ∃ (F : Parameters → ComplexFunctions) (C : Parameters → ℂ),
      P k F ∧ Differentiable ℂ C ∧
      (∀ z ∈ kpComplexDominantRegion r, C z = kpComplexCoordinateJacquetIntegral (F z)) ∧ C t ≠ 0)
    (h23 : KPEisensteinWhittakerOnSections D c hOpen hπ hA σ hσ ε T)
    (j : KPComplexPlaceLiftFamily D)
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g) :
    KPFiniteWhittakerOnSections D c hOpen hπ hA σ hσ ε T P j := by
  classical
  intro ω l sections hω hl χ hχ Λ hΛ Eis U hEis hmer ψ hψ hψK hψ1 hψC k s hk J hJ roots W shift
  have hn : 0 < n := NeZero.pos n
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) univ := fun i j hij => (hΛ i j hij).1
  have H := h23 ω l hω hl χ hχ Λ hΛ Eis U hEis hmer ψ hψ hψK hψ1
  have hre : ∀ v (i j : Fin r), i < j → (s v i - s v j).re = l i - l j := fun v i j hij =>
    hl.re_sub_of_infiniteComponent hχ hk v hij
  -- the functions of `ν` that enter the construction
  obtain ⟨Lp, hLp⟩ : ∃ Lp : (Fin r → ℂ) → ℂ,
      ∀ ν, Lp ν = ∏ p ∈ roots, Λ p.1 p.2 (1 + shift ν p.1 p.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Lm, hLm⟩ : ∃ Lm : (Fin r → ℂ) → ℂ,
      ∀ ν, Lm ν = ∏ p ∈ roots, Λ p.1 p.2 (shift ν p.1 p.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Γd, hΓd⟩ : ∃ Γd : (Fin r → ℂ) → ℂ, ∀ ν, Γd ν = ∏ p ∈ roots, ∏ v : Place,
      gammaComplex.denominator (shift ν p.1 p.2 + (n : ℂ) * (s v p.1 - s v p.2) +
        (((n : ℤ) * (k v p.1 - k v p.2)).natAbs : ℂ) / 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Nprod, hNprod⟩ : ∃ N : (Fin r → ℂ) → ℂ,
      ∀ ν, N ν = ∏ v : Place, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin r → ℂ), S = {ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
      AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧ AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} :=
    ⟨_, rfl⟩
  have hπN : (0 : ℂ) < (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) :=
    pow_pos (Complex.zero_lt_real.mpr Real.pi_pos) _
  have hFRL : ∀ ν, ∏ p ∈ roots, kpFiniteRootLFunction n k s p.1 p.2 (Λ p.1 p.2) (shift ν p.1 p.2) =
      Lm ν * Γd ν := by
    intro ν
    rw [hLm, hΓd, ← Finset.prod_mul_distrib]
    rfl
  have hΓdd : Differentiable ℂ Γd := by
    rw [show Γd = _ from funext hΓd]
    refine differentiable_finset_prod_fun fun p _ => differentiable_finset_prod_fun fun v _ => ?_
    have hf : Differentiable ℂ fun ν : Fin r → ℂ => (n : ℂ) * (ν p.1 - ν p.2) +
        (n : ℂ) * (s v p.1 - s v p.2) + (((n : ℤ) * (k v p.1 - k v p.2)).natAbs : ℂ) / 2 := by
      fun_prop
    exact Complex.differentiable_Gammaℂ_inv.comp hf
  -- the local data at an exceptional character
  have hexcloc : IsKPAdelicExceptionalCharacter D c ω →
      (∀ v, s v ∈ kpComplexDominantRegion r) ∧ 0 < Nprod 0 ∧ 0 < Γd 0 := by
    intro hex
    have hkt : ∀ v (i j : Fin r), i < j →
        k v i = k v j ∧ (n : ℂ) * (s v i - s v j) = (j.val : ℂ) - i.val :=
      fun v i j hij => hex.eq_of_infiniteComponents hχ hk v hij.le
    refine ⟨fun v => mem_kpComplexDominantRegion_of_mul_sub_eq hn fun i j hij =>
      (hkt v i j hij).2, ?_, ?_⟩
    · rw [hNprod]
      simp only [add_zero]
      exact Finset.prod_pos fun v _ => kpComplexNormalizedWhittakerFactor_pos
        (fun i j hij => (hkt v i j hij).1) (fun i j hij => (hkt v i j hij).2)
    · rw [hΓd]
      refine Finset.prod_pos fun p hp => Finset.prod_pos fun v _ => ?_
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact gammaComplex_denominator_exceptional_pos hp' (hkt v p.1 p.2 hp').1
        (hkt v p.1 p.2 hp').2 (by simp [shift])
  -- the constant of the residue
  obtain ⟨a, ha, haeq⟩ : ∃ a : ℝ, 0 < a ∧ (IsKPAdelicExceptionalCharacter D c ω →
      ∀ a' : ℝ, 0 < a' → Tendsto Lp (𝓝[S] 0) (𝓝 (a' : ℂ)) → (𝓝[S] (0 : Fin r → ℂ)).NeBot →
        (a : ℂ) * (Nprod 0 * Γd 0) = (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * a') := by
    by_cases hc : IsKPAdelicExceptionalCharacter D c ω ∧
        ∃ a' : ℝ, 0 < a' ∧ Tendsto Lp (𝓝[S] 0) (𝓝 (a' : ℂ))
    · obtain ⟨hex, a', ha', hLa'⟩ := hc
      obtain ⟨-, hN0, hΓ0⟩ := hexcloc hex
      have hz : 0 < (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * a' *
          (Nprod 0 * Γd 0)⁻¹ :=
        mul_pos (mul_pos hπN (Complex.zero_lt_real.mpr ha')) (complex_inv_pos (mul_pos hN0 hΓ0))
      obtain ⟨hzre, hzim⟩ := Complex.pos_iff.mp hz
      refine ⟨_, hzre, fun _ a'' _ hLa'' hne => ?_⟩
      have := hne
      have h1 : (a'' : ℂ) = a' := tendsto_nhds_unique hLa'' hLa'
      have h2 : ((((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * a' *
          (Nprod 0 * Γd 0)⁻¹).re : ℝ) : ℂ) =
          (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * a' * (Nprod 0 * Γd 0)⁻¹ :=
        Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, hzim])
      rw [h2, h1]
      exact inv_mul_cancel_right₀ (mul_pos hN0 hΓ0).ne' _
    · exact ⟨1, one_pos, fun hex a' ha' hLa' _ => absurd ⟨hex, a', ha', hLa'⟩ hc⟩
  refine ⟨a, ha, fun G => ?_⟩
  intro factors hG
  -- entire continuations and reference families
  have hent : ∀ F : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ,
      (∀ v, P (k v) (F v)) →
      ∃ C : Place → (Fin r → ℂ) → ℂ, (∀ v, Differentiable ℂ (C v)) ∧
        ∀ v, ∀ t ∈ kpComplexDominantRegion r, C v t = kpComplexCoordinateJacquetIntegral (F v t) := by
    intro F hF
    choose C hC hCJ using fun v => kpComplexJacquetEntireContinuation r (k v) (F v) (hP _ _ (hF v))
    exact ⟨C, hC, hCJ⟩
  have href : ∀ t : Place → Parameters, ∃ (F : Place → Parameters → ComplexFunctions)
      (C : Place → Parameters → ℂ), (∀ v, P (k v) (F v)) ∧ (∀ v, Differentiable ℂ (C v)) ∧
      (∀ v, ∀ z ∈ kpComplexDominantRegion r, C v z = kpComplexCoordinateJacquetIntegral (F v z)) ∧
      ∀ v, C v (t v) ≠ 0 := by
    intro t
    choose F C hF hFd hFJ hF0 using fun v => hRef (k v) (t v)
    exact ⟨F, C, hF, hFd, hFJ, hF0⟩
  have hcross : ∀ (F F' : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ)
      (f f' : D.cocycle.Extension → ℂ) (C C' : Place → (Fin r → ℂ) → ℂ),
      (∀ v, P (k v) (F v)) → (∀ v, P (k v) (F' v)) →
      factors F f → factors F' f' →
      (∀ v, Differentiable ℂ (C v)) → (∀ v, Differentiable ℂ (C' v)) →
      (∀ v, ∀ t ∈ kpComplexDominantRegion r,
        C v t = kpComplexCoordinateJacquetIntegral (F v t)) →
      (∀ v, ∀ t ∈ kpComplexDominantRegion r,
        C' v t = kpComplexCoordinateJacquetIntegral (F' v t)) →
      ∀ ν ∈ U, W (Eis ν f) * ∏ v, C' v (s v + ν) = W (Eis ν f') * ∏ v, C v (s v + ν) := by
    intro F F' f f' C C' hF hF' hf hf' hC hC' hCJ hCJ'
    -- Extend the convergence identity to all sections. Meromorphy is used only at f and f'.
    let E (ν : Parameters) (g : D.cocycle.Extension → ℂ) :=
      if g ∈ sections then Eis ν g else
        kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) g ν)
    have he (ν : Parameters) (g : D.cocycle.Extension → ℂ) (hg : g ∈ sections) :
        E ν g = Eis ν g := ite_eq_left hg
    have heis : ∀ ν : Parameters, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ g ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ B : Parameters → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) g B →
          E ν g = kpEisensteinSeries D σ (B ν) := by
      intro ν hν g _ B hB
      by_cases hg : g ∈ sections
      · exact (he ν g hg).trans (hEis ν hν g hg B hB)
      · rw [hB.eq_flatBorelFamily]
        exact ite_eq_right hg
    have hw (g : D.cocycle.Extension → ℂ) (hg : g ∈ sections) :
        IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => W (E ν g)) U := by
      simp only [fun ν => he ν g hg]
      exact (H g hg).1.1
    intro ν hν
    rw [← he ν f hf.1, ← he ν f' hf'.1]
    exact kpEisensteinWhittaker_mul_prod_entire_comm c hOpen hπ hA σ hσ hω hl hsec heis ψ hψ
      hψK hψ1 hψC (hT ω hf.1) (hT ω hf'.1) (hw f hf.1) (hw f' hf'.1)
      (fun v => hP _ _ (hF v)) (fun v => hP _ _ (hF' v)) s hf.2 hf'.2 hC hC' hCJ hCJ' ν hν
  obtain ⟨νs, -, hνs⟩ := exists_mem_kpEisensteinConvergenceSet_add_mem_kpComplexDominantRegion l s
  obtain ⟨F₀, B₀, hF₀, hF₀d, hF₀J, hF₀0⟩ := href fun v => s v + νs
  obtain ⟨f₀, hf₀⟩ := hG F₀ hF₀
  have hUo : IsOpen U := (hmer f₀ hf₀.1 1).1
  have hUd : Dense U := (hmer f₀ hf₀.1 1).2.1
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : (Fin r → ℂ) → ℂ,
      ∀ ν, C₀ ν = ∏ v, B₀ v (s v + ν) := ⟨_, fun _ => rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ g : (Fin r → ℂ) → ℂ,
      ∀ ν, g ν = ∏ v, (kpComplexMetaplecticGammaFactor n (k v) (s v + ν))⁻¹ := ⟨_, fun _ => rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ g : (Fin r → ℂ) → ℂ,
      ∀ ν, g ν = ∏ v, (kpComplexMetaplecticLProduct n (k v) (s v + ν))⁻¹ := ⟨_, fun _ => rfl⟩
  have hC₀d : Differentiable ℂ C₀ := by
    rw [show C₀ = _ from funext hC₀]
    exact differentiable_prod_comp_add
      (C := B₀) hF₀d s
  have hG1d : Differentiable ℂ G1 := by
    rw [show G1 = _ from funext hG1]
    exact differentiable_prod_comp_add
      (C := fun v t => (kpComplexMetaplecticGammaFactor n (k v) t)⁻¹)
      (fun v => differentiable_kpComplexMetaplecticGammaFactor_inv (k v)) s
  have hE2d : Differentiable ℂ E2 := by
    rw [show E2 = _ from funext hE2]
    exact differentiable_prod_comp_add
      (C := fun v t => (kpComplexMetaplecticLProduct n (k v) t)⁻¹)
      (fun v => differentiable_kpComplexMetaplecticLProduct_inv (k v)) s
  have hNG : ∀ ν, Nprod ν = G1 ν * (E2 ν)⁻¹ := by
    intro ν
    simp only [hNprod, hG1, hE2, kpComplexNormalizedWhittakerFactor, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, inv_inv]
  have hNinv : ∀ ν, (Nprod ν)⁻¹ =
      (∏ v, kpComplexMetaplecticGammaFactor n (k v) (s v + ν)) * E2 ν := by
    intro ν
    simp only [hNG, hG1, Finset.prod_inv_distrib, mul_inv, inv_inv]
  have hGE : ∀ ν, (∀ v, ∀ i j : Fin r, i < j →
      -((n : ℝ)⁻¹) < ((s v + ν) i - (s v + ν) j).re) → G1 ν ≠ 0 ∧ E2 ν ≠ 0 := by
    intro ν hν
    rw [hG1, hE2]
    exact ⟨Finset.prod_ne_zero_iff.mpr fun v _ =>
        inv_ne_zero (kpComplexMetaplecticGammaFactor_ne_zero (k v) (hν v)),
      Finset.prod_ne_zero_iff.mpr fun v _ =>
        inv_ne_zero (kpComplexMetaplecticLProduct_ne_zero hn (k v) (hν v))⟩
  have hdomneg : ∀ t ∈ kpComplexDominantRegion r, ∀ i j : Fin r, i < j →
      -((n : ℝ)⁻¹) < (t i - t j).re := fun t ht i j hij =>
    lt_trans (neg_neg_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))) (ht i j hij)
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin r → ℂ) → ℂ, ∀ ν, Q ν = G1 ν * C₀ ν * E2 ν := ⟨_, fun _ => rfl⟩
  have hQd : Differentiable ℂ Q := by
    rw [show Q = _ from funext hQ]
    exact (hG1d.mul hC₀d).mul hE2d
  have hQs : Q νs ≠ 0 := by
    obtain ⟨h1, h2⟩ := hGE νs fun v => hdomneg _ (hνs v)
    rw [hQ, hC₀]
    exact mul_ne_zero (mul_ne_zero h1 (Finset.prod_ne_zero_iff.mpr fun v _ => hF₀0 v)) h2
  have hRo : IsOpen {ν | Q ν ≠ 0} := isOpen_ne_fun hQd.continuous continuous_const
  have hRd : Dense {ν | Q ν ≠ 0} :=
    Langlands.Analysis.SeveralComplex.dense_ne_zero hQd fun h => hQs (congrFun h νs)
  have hΩo := fun b : ℂ => isOpen_setOf_forall_analyticAt_affine (r := r) n b Λ
  have hΩd := fun b : ℂ => dense_setOf_forall_analyticAt_affine (r := r) n b hΛm
  obtain ⟨V, hV⟩ : ∃ V : Set (Fin r → ℂ), V = U ∩
      {ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (0 + n * (ν i - ν j))} ∩
      {ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} ∩
      {ν | Q ν ≠ 0} := ⟨_, rfl⟩
  have hVmem : ∀ ν ∈ V, ν ∈ U ∧
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (0 + n * (ν i - ν j))) ∧
      (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))) ∧ Q ν ≠ 0 := by
    rw [hV]
    rintro ν ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  have hVo : IsOpen V := by
    rw [hV]
    exact ((hUo.inter (hΩo 0)).inter (hΩo 1)).inter hRo
  have hVd : Dense V := by
    rw [hV]
    exact ((hUd.inter_of_isOpen_left (hΩd 0) hUo).inter_of_isOpen_left (hΩd 1)
      (hUo.inter (hΩo 0))).inter_of_isOpen_left hRd ((hUo.inter (hΩo 0)).inter (hΩo 1))
  have hVne : ∀ ν ∈ V, G1 ν ≠ 0 ∧ C₀ ν ≠ 0 ∧ E2 ν ≠ 0 := by
    intro ν hν
    have hq := (hVmem ν hν).2.2.2
    rw [hQ] at hq
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hq),
      right_ne_zero_of_mul (left_ne_zero_of_mul hq), right_ne_zero_of_mul hq⟩
  have hVN : ∀ ν ∈ V, Nprod ν ≠ 0 := fun ν hν => by
    rw [hNG]
    exact mul_ne_zero (hVne ν hν).1 (inv_ne_zero (hVne ν hν).2.2)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin r → ℂ) → ℂ, ∀ ν, Φ ν =
      (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * W (Eis ν f₀) *
        (Nprod ν * C₀ ν)⁻¹ := ⟨_, fun _ => rfl⟩
  -- the residue limits of the normalized products
  have hXC : IsKPAdelicExceptionalCharacter D c ω →
      ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D sections Λ Eis U θ →
      ∀ (F' : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ) (f' : D.cocycle.Extension → ℂ)
        (C' : Place → (Fin r → ℂ) → ℂ),
      (∀ v, P (k v) (F' v)) → factors F' f' →
      (∀ v, Differentiable ℂ (C' v)) →
      (∀ v, ∀ t ∈ kpComplexDominantRegion r,
        C' v t = kpComplexCoordinateJacquetIntegral (F' v t)) →
      Tendsto (fun ν => Φ ν * (Lm ν)⁻¹ * ∏ v, C' v (s v + ν)) (𝓝[V] 0)
        (𝓝 ((a : ℂ) * Γd 0 * W (θ f'))) := by
    intro hex θ hθ F' f' C' hF' hf' hC' hC'J
    obtain ⟨hsd, hN0, hΓ0⟩ := hexcloc hex
    have hVS : V ⊆ S := by
      intro ν hν
      obtain ⟨h1, h2, h3, -⟩ := hVmem ν hν
      rw [hS]
      exact ⟨h1, fun i j hij => ⟨by simpa only [zero_add] using h2 i j hij, h3 i j hij⟩⟩
    have hVnb : (𝓝[V] (0 : Fin r → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hVd 0)
    have hSnb : (𝓝[S] (0 : Fin r → ℂ)).NeBot := hVnb.mono (nhdsWithin_mono _ hVS)
    obtain ⟨a', ha', hLa', hlim⟩ := (H f' hf'.1).2 hex θ hθ
    rw [← hS] at hLa' hlim
    have hLa2 : Tendsto Lp (𝓝[S] 0) (𝓝 (a' : ℂ)) := hLa'.congr fun ν => (hLp ν).symm
    have hlim2 : Tendsto (fun ν => (Lm ν)⁻¹ * (Lp ν * W (Eis ν f'))) (𝓝[S] 0)
        (𝓝 ((a' : ℂ) * W (θ f'))) := hlim.congr fun ν => by rw [hLp, hLm]
    have haa := haeq hex a' ha' hLa2 hSnb
    have hNt : Tendsto Nprod (𝓝[V] 0) (𝓝 (Nprod 0)) := by
      have h : Tendsto Nprod (𝓝 0) (𝓝 (Nprod 0)) := by
        rw [show Nprod = _ from funext hNprod]
        exact tendsto_finsetProd _ fun v _ =>
          ((continuousAt_kpComplexNormalizedWhittakerFactor hn (k v)
            (show s v + 0 ∈ kpComplexClosedDominantRegion r by
              rw [add_zero]; exact fun i j hij => (hsd v i j hij).le)).1.tendsto).comp
            (tendsto_const_nhds.add tendsto_id)
      exact h.mono_left nhdsWithin_le_nhds
    have h1 := (tendsto_const_nhds (x := (Real.pi : ℂ) ^ (Fintype.card Place * roots.card))).mul
      ((hlim2.mono_left (nhdsWithin_mono _ hVS)).mul (hNt.inv₀ hN0.ne'))
    have hval : (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * ((a' : ℂ) * W (θ f') *
        (Nprod 0)⁻¹) = (a : ℂ) * Γd 0 * W (θ f') := by
      have hN1 : Nprod 0 * (Nprod 0)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
      linear_combination (-(W (θ f') * (Nprod 0)⁻¹)) * haa + ((a : ℂ) * Γd 0 * W (θ f')) * hN1
    rw [hval] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun ν hν => ?_)
    obtain ⟨hU, -, -, -⟩ := hVmem ν hν
    have hC0 : C₀ ν * (C₀ ν)⁻¹ = 1 := mul_inv_cancel₀ (hVne ν hν).2.1
    have hx : W (Eis ν f₀) * ∏ v, C' v (s v + ν) = W (Eis ν f') * C₀ ν := by
      rw [hC₀]
      exact hcross F₀ F' f₀ f' B₀ C' hF₀ hF'
        hf₀ hf' hF₀d hC' hF₀J hC'J ν hU
    beta_reduce
    rw [hΦ]
    generalize W (Eis ν f₀) = w₀ at hx ⊢
    generalize W (Eis ν f') = w' at hx ⊢
    linear_combination
      (-((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * (Lm ν)⁻¹ * (Nprod ν)⁻¹ *
        (C₀ ν)⁻¹)) * hx -
      ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * (Lm ν)⁻¹ * (Nprod ν)⁻¹ * w') *
        hC0
  refine ⟨Φ, V, ?_, fun ν hν => (hVmem ν hν).1, fun ν hν i j hij => ?_, ?_, ?_⟩
  · -- meromorphy of `Φ`
    have m1 : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) Lp
        {ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} :=
      IsMeromorphicOn.congr_mono (isMeromorphicOn_prod_roots_affine hΛm 1 (hΩo 1) (hΩd 1)
        fun ν h => h) (hΩo 1) (hΩd 1) subset_rfl fun ν _ => hLp ν
    have m3 : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => (Nprod ν * C₀ ν)⁻¹) {ν | Q ν ≠ 0} := by
      refine isMeromorphicOn_of_eqOn_div hRo hRd (hG1d.mul hC₀d) hE2d (fun ν hν => ?_)
        (fun ν _ => ?_)
      · have hq : Q ν ≠ 0 := hν
        rw [hQ] at hq
        exact left_ne_zero_of_mul hq
      · rw [hNG, Pi.mul_apply]
        simp only [mul_inv, inv_inv]
        ring
    have hm := (((isMeromorphicOn_const (E := Fin r → ℂ)
      ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card))).mul m1).mul (H f₀ hf₀.1).1.1).mul m3
    refine IsMeromorphicOn.congr_mono (hm.restrict_domain hVo hVd ?_) hVo hVd subset_rfl
      fun ν _ => ?_
    · intro ν hν
      obtain ⟨h1, -, h3, h4⟩ := hVmem ν hν
      exact ⟨⟨⟨mem_univ _, h3⟩, h1⟩, h4⟩
    · rw [hΦ]
      rfl
  · -- analyticity of the completed L-functions on `V`
    obtain ⟨-, h2, h3, -⟩ := hVmem ν hν
    have h2' := h2 i j hij
    rw [zero_add] at h2'
    exact ⟨h2', h3 i j hij⟩
  · -- holomorphy near the closed positive chamber off the root hyperplanes
    intro ν₀ hν₀ hnot
    have hcl : ∀ v, s v + ν₀ ∈ kpComplexClosedDominantRegion r := by
      intro v i j hij
      have h1 := hre v i j hij
      have h2 := hν₀ i j hij
      simp only [Pi.add_apply, Complex.add_re, Complex.sub_re] at h1 ⊢
      linarith
    obtain ⟨F₁, B₁, hF₁, hF₁d, hF₁J, hF₁0⟩ := href fun v => s v + ν₀
    obtain ⟨f₁, hf₁⟩ := hG F₁ hF₁
    obtain ⟨T₀, hT₀, h, hhd, hheq⟩ := (H f₁ hf₁.1).1.2 ν₀ hν₀ hnot
    obtain ⟨C₁, hC₁⟩ : ∃ C₁ : (Fin r → ℂ) → ℂ,
        ∀ ν, C₁ ν = ∏ v, B₁ v (s v + ν) :=
      ⟨_, fun _ => rfl⟩
    have hC₁d : Differentiable ℂ C₁ := by
      rw [show C₁ = _ from funext hC₁]
      exact differentiable_prod_comp_add
        (C := B₁) hF₁d s
    have hC₁0 : C₁ ν₀ ≠ 0 := by
      rw [hC₁]
      exact Finset.prod_ne_zero_iff.mpr fun v _ => hF₁0 v
    have hNo : IsOpen {ν | ∀ v, s v + ν ∈
        {t : Fin r → ℂ | ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re}} :=
      isOpen_setOf_forall_add_mem s fun _ => isOpen_setOf_neg_inv_lt_re_sub n r
    refine ⟨T₀ ∩ {ν | ∀ v, s v + ν ∈
        {t : Fin r → ℂ | ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re}} ∩
        {ν | C₁ ν ≠ 0},
      inter_mem (inter_mem hT₀ (hNo.mem_nhds fun v =>
        neg_inv_lt_re_sub_of_mem_closedDominant hn (hcl v)))
        ((isOpen_ne_fun hC₁d.continuous continuous_const).mem_nhds hC₁0),
      fun ν => (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * h ν *
        ((∏ v, kpComplexMetaplecticGammaFactor n (k v) (s v + ν)) * E2 ν) * (C₁ ν)⁻¹,
      ?_, ?_⟩
    · intro ν hν
      obtain ⟨⟨hν1, hν2⟩, hν3⟩ := hν
      have hΓ : DifferentiableAt ℂ
          (fun ν => ∏ v, kpComplexMetaplecticGammaFactor n (k v) (s v + ν)) ν :=
        differentiableAt_finset_prod_fun
          (g := fun v ν => kpComplexMetaplecticGammaFactor n (k v) (s v + ν)) fun v _ =>
          (differentiableAt_kpComplexMetaplecticGammaFactor (k v) (hν2 v)).comp ν
            ((differentiable_const _).add differentiable_id ν)
      exact (((differentiableWithinAt_const _).mul
        ((hhd ν hν1).mono fun x hx => hx.1.1)).mul
          (hΓ.mul (hE2d ν)).differentiableWithinAt).mul
        ((hC₁d ν).inv hν3).differentiableWithinAt
    · intro ν hν
      obtain ⟨⟨⟨hνT₀, -⟩, hνC₁⟩, hνV⟩ := hν
      obtain ⟨hU, -, hΩ1, -⟩ := hVmem ν hνV
      have hC1 : C₁ ν * (C₁ ν)⁻¹ = 1 := mul_inv_cancel₀ hνC₁
      have hC0 : C₀ ν * (C₀ ν)⁻¹ = 1 := mul_inv_cancel₀ (hVne ν hνV).2.1
      have hx : W (Eis ν f₀) * C₁ ν = W (Eis ν f₁) * C₀ ν := by
        rw [hC₁, hC₀]
        exact hcross F₀ F₁ f₀ f₁ B₀
          B₁ hF₀ hF₁ hf₀ hf₁ hF₀d hF₁d
          hF₀J hF₁J ν hU
      have hh : Lp ν * W (Eis ν f₁) = h ν := by
        rw [hLp]
        exact hheq ν ⟨hνT₀, hU⟩ hΩ1
      beta_reduce
      rw [hΦ, ← hNinv ν, ← hh]
      generalize W (Eis ν f₀) = w₀ at hx ⊢
      generalize W (Eis ν f₁) = w₁ at hx ⊢
      linear_combination
        ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * (Nprod ν)⁻¹ * (C₀ ν)⁻¹ *
          (C₁ ν)⁻¹) * hx -
        ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * (Nprod ν)⁻¹ * w₀ *
          (C₀ ν)⁻¹) * hC1 +
        ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * (Nprod ν)⁻¹ * w₁ *
          (C₁ ν)⁻¹) * hC0
  · -- the factorization and the residue for each tensor section
    intro F f hF hf archimedean
    obtain ⟨CF, hCFd, hCFJ⟩ := hent F hF
    refine ⟨?_, fun hex θ hθ => ?_⟩
    · choose UJ hUJm hUJeq using fun v => hJ v (F v) (hF v)
      have hJc : ∀ v, ∀ t ∈ UJ v, J v t (F v t) = CF v t := fun v t ht =>
        (hUJm v).eq_of_eqOn_isOpen (isMeromorphicOn_univ_of_differentiable_entire (hCFd v))
          (isOpen_kpComplexDominantRegion r) (kpComplexDominantRegion_nonempty r)
          (fun t' ht' h1 _ => (hUJeq v t' h1 ht').trans (hCFJ v t' ht').symm) t ht (mem_univ t)
      obtain ⟨V', hV'⟩ : ∃ V' : Set (Fin r → ℂ), V' = V ∩ {ν | ∀ v, s v + ν ∈ UJ v} :=
        ⟨_, rfl⟩
      have hV'o : IsOpen V' := by
        rw [hV']
        exact hVo.inter (isOpen_setOf_forall_add_mem s fun v => (hUJm v).1)
      have hV'd : Dense V' := by
        rw [hV']
        exact hVd.inter_of_isOpen_left
          (dense_setOf_forall_add_mem s (fun v => (hUJm v).1) fun v => (hUJm v).2.1) hVo
      have hV'sub : ∀ ν ∈ V', ν ∈ V ∧ ∀ v, s v + ν ∈ UJ v := by
        rw [hV']
        exact fun ν h => h
      have harch : ∀ ν ∈ V', archimedean ν = Nprod ν * ∏ v, CF v (s v + ν) := by
        intro ν hν
        show ∏ v, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) *
          J v (s v + ν) (F v (s v + ν)) = _
        rw [hNprod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v _ => by rw [hJc v _ ((hV'sub ν hν).2 v)]
      refine ⟨V', fun ν hν => (hV'sub ν hν).1, ?_, fun ν hν => ?_⟩
      · refine isMeromorphicOn_of_eqOn_div hV'o hV'd hE2d
          (hG1d.mul (differentiable_prod_comp_add hCFd s)) (fun ν hν => ?_) (fun ν hν => ?_)
        · exact (hVne ν (hV'sub ν hν).1).2.2
        · rw [harch ν hν, hNG, Pi.mul_apply]
          ring
      · obtain ⟨hνV, -⟩ := hV'sub ν hν
        obtain ⟨hU, -, -, -⟩ := hVmem ν hνV
        have hN1 : Nprod ν * (Nprod ν)⁻¹ = 1 := mul_inv_cancel₀ (hVN ν hνV)
        have hC0 : C₀ ν * (C₀ ν)⁻¹ = 1 := mul_inv_cancel₀ (hVne ν hνV).2.1
        have hx : W (Eis ν f₀) * ∏ v, CF v (s v + ν) = W (Eis ν f) * C₀ ν := by
          rw [hC₀]
          exact hcross F₀ F f₀ f B₀ CF
            hF₀ hF hf₀ hf hF₀d hCFd hF₀J hCFJ ν hU
        rw [harch ν hν, hΦ]
        have hL := hLp ν
        generalize W (Eis ν f₀) = w₀ at hx ⊢
        generalize W (Eis ν f) = w at hx ⊢
        linear_combination
          ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * Nprod ν * (Nprod ν)⁻¹ *
            (C₀ ν)⁻¹) * hx +
          ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * w * C₀ ν * (C₀ ν)⁻¹) *
            hN1 +
          ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * Lp ν * w) * hC0 +
          ((Real.pi : ℂ) ^ (Fintype.card Place * roots.card) * w) * hL
    · -- the residue
      obtain ⟨hsd, hN0, hΓ0⟩ := hexcloc hex
      have hVnb : (𝓝[V] (0 : Fin r → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hVd 0)
      obtain ⟨Fs, Bs, hFs, hFsd, hFsJ, hFs0⟩ := href s
      obtain ⟨fs, hfs⟩ := hG Fs hFs
      have hXs := hXC hex θ hθ Fs fs Bs
        hFs hfs hFsd hFsJ
      have hXF := hXC hex θ hθ F f CF hF hf hCFd hCFJ
      have hcont : ∀ C : Place → (Fin r → ℂ) → ℂ, (∀ v, Differentiable ℂ (C v)) →
          Tendsto (fun ν => ∏ v, C v (s v + ν)) (𝓝[V] 0) (𝓝 (∏ v, C v (s v))) := by
        intro C hC
        have h := ((differentiable_prod_comp_add hC s).continuous.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := V))
        simpa only [add_zero] using h
      have hCs0 : ∏ v, Bs v (s v) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ => hFs0 v
      -- the limit of `Φ · Λ⁻¹`
      have hX : Tendsto (fun ν => Φ ν * (Lm ν)⁻¹) (𝓝[V] 0)
          (𝓝 ((a : ℂ) * Γd 0 * W (θ fs) /
            ∏ v, Bs v (s v))) := by
        have hd := hXs.div (hcont _ hFsd) hCs0
        refine hd.congr' ?_
        have hev : ∀ᶠ ν in 𝓝[V] (0 : Fin r → ℂ),
            ∏ v, Bs v (s v + ν) ≠ 0 :=
          (hcont _ hFsd).eventually_ne hCs0
        filter_upwards [hev] with ν hν
        exact mul_div_cancel_right₀ _ hν
      -- comparison of the limits for `F` and for the reference family
      have hcomp : (a : ℂ) * Γd 0 * W (θ fs) /
          (∏ v, Bs v (s v)) * ∏ v, CF v (s v) =
          (a : ℂ) * Γd 0 * W (θ f) :=
        tendsto_nhds_unique (hX.mul (hcont CF hCFd)) hXF
      have hJF : ∏ v, kpComplexCoordinateJacquetIntegral (F v (s v)) = ∏ v, CF v (s v) :=
        Finset.prod_congr rfl fun v _ => (hCFJ v (s v) (hsd v)).symm
      have hΓt : Tendsto (fun ν => (Γd ν)⁻¹) (𝓝[V] 0) (𝓝 (Γd 0)⁻¹) :=
        ((hΓdd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).inv₀ hΓ0.ne'
      have hfin := (hX.mul hΓt).mul (tendsto_const_nhds (x := ∏ v, CF v (s v)))
      have hval : (a : ℂ) * Γd 0 * W (θ fs) /
          (∏ v, Bs v (s v)) * (Γd 0)⁻¹ *
          ∏ v, CF v (s v) = (a : ℂ) * W (θ f) := by
        have hΓ1 : Γd 0 * (Γd 0)⁻¹ = 1 := mul_inv_cancel₀ hΓ0.ne'
        linear_combination (Γd 0)⁻¹ * hcomp + ((a : ℂ) * W (θ f)) * hΓ1
      rw [hval] at hfin
      refine hfin.congr fun ν => ?_
      rw [hFRL ν, hJF, mul_inv]
      ring

/-- **Corollary II.2.4 from Theorem II.2.3.** On the cover given by `D`, with continuous complex
splittings `j` and a finite coefficient group, the first and third assertions of Theorem II.2.3
imply the continuation, singularity bound and residue of the finite Whittaker coefficient. -/
theorem kpFiniteWhittakerContinuationProperties_of_eisensteinWhittakerContinuationProperties
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ)
    (h23 : KPEisensteinWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε)
    (j : KPComplexPlaceLiftFamily D)
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g) :
    KPFiniteWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε j := by
  refine kpFiniteWhittakerOnSections_of_eisensteinWhittakerOnSections D c hOpen hπ hA σ hσ ε
    (kpEisensteinSections D c σ hOpen hπ hA hσ) (fun _ => le_rfl) IsKPComplexFlatFamily
    (fun _ _ h => h) ?_ h23 j hsec
  intro k t
  obtain ⟨F, hF, hd, hn⟩ := exists_isKPComplexFlatFamily_jacquetIntegral_ne_zero k t
  exact ⟨F, _, hF, hd, fun _ _ => rfl, hn⟩

/-- **Corollary II.2.4 of Kazhdan and Patterson from Theorem II.2.3.** The first and third
assertions of Theorem II.2.3 for the number field covers of Kazhdan and Patterson imply the
continuation, the singularity bound and the residue of the finite Whittaker coefficient of the
Eisenstein series over every totally complex field. -/
theorem kpFiniteWhittakerContinuation_of_eisensteinWhittakerContinuation
    (h : KPEisensteinWhittakerContinuationStatement.{u}) :
    KPFiniteWhittakerContinuationStatement.{u} := by
  intro K _ _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor D _ _ hOpen hπ ε j hε hj
  exact kpFiniteWhittakerContinuationProperties_of_eisensteinWhittakerContinuationProperties
    D c hOpen hπ _ _ _ ε (h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) j
    fun v => (hj v).2

end Reduction

end Langlands.KazhdanPatterson

