import Langlands.Covering.KazhdanPatterson.KPComplexJacquetIntegrandSplit
import Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetSwap

/-!
# Exchanging the complex components of two Jacquet integrals

Let `f` and `f'` be sections of the number field cover over a totally complex field that factor
with the same function `G` on the finite cover and with complex components `F` and `F'`. By the
splitting of the Jacquet integrand (`kpJacquetIntegrand_one_eq_mul`) and the exchange of the
complementary parts of two Haar integrals, the Jacquet integrals `J(f_ν)` and `J(f'_ν)` satisfy
`J(f_ν) · R(F') = R(F) · J(f'_ν)`, where `R(F)` is the integral of the complex factor of `F`
against any fixed function `c` of the finite part of the coordinates.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S∞" => kpArchimedeanPlaces K

/-- **Exchange of the complex components.** For two sections `f`, `f'` factoring with the same
function `G` on the finite cover and complex components `F`, `F'`, a family `xb` whose image is
`σ(w₀)⁻¹`, a Haar measure `μ` on `𝔸_K` and any function `c` of the coordinates,
`J(f_ν) · R(F') = R(F) · J(f'_ν)`, with `J` the Jacquet integral at `1` and
`R(F) = ∫ kpArchimedeanJacquetFactor(F)(1_∞ • Y) · c(Y - 1_∞ • Y) dY`. -/
theorem kpJacquetIntegral_mul_kpPlaceSetSplitIntegral_comm
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : letI : MeasurableSpace (Adeles K) := borel (Adeles K); μ.IsAddHaarMeasure)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {f f' : D.cocycle.Extension → ℂ} {G : kpFiniteAdelicCover D → ℂ}
    {F F' : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ}
    (hf : IsKPComplexSectionFactorization D j f G F)
    (hf' : IsKPComplexSectionFactorization D j f' G F') (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (c : (W → Adeles K) → ℂ) :
    letI := D.adelicTopology
    kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (flatBorelFamily p f ν) 1 *
      kpPlaceSetSplitIntegral μ S∞ (kpArchimedeanJacquetFactor j xb F' ν ψ) c =
    kpPlaceSetSplitIntegral μ S∞ (kpArchimedeanJacquetFactor j xb F ν ψ) c *
      kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (flatBorelFamily p f' ν) 1 := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ
  let P : (W → Adeles K) →+ (W → Adeles K) :=
    { toFun := fun Y => kpPlaceSetIdempotent S∞ • Y
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have hP : Continuous P := continuous_const_smul _
  have hPP : ∀ Y, P (P Y) = P Y := fun Y => by
    change kpPlaceSetIdempotent S∞ • kpPlaceSetIdempotent S∞ • Y = kpPlaceSetIdempotent S∞ • Y
    rw [smul_smul, kpPlaceSetIdempotent_mul_self]
  have hJ : ∀ {f₀ : D.cocycle.Extension → ℂ}
      {F₀ : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ},
      IsKPComplexSectionFactorization D j f₀ G F₀ →
      kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (flatBorelFamily p f₀ ν) 1 =
        ∫ Y, kpArchimedeanJacquetFactor j xb F₀ ν ψ (P Y) *
          kpFiniteJacquetFactor hA j xb G ν ψ (Y - P Y) ∂(Measure.pi fun _ => μ) := by
    intro f₀ F₀ hf₀
    rw [kpJacquetIntegral]
    congr 1
    funext Y
    exact kpJacquetIntegrand_one_eq_mul hA hOpen hπ σ hσ hsec hxb hf₀ ν ψ Y
  rw [hJ hf, hJ hf', kpPlaceSetSplitIntegral, kpPlaceSetSplitIntegral]
  exact Langlands.Covering.integral_projection_mul_integral_projection_swap
    (Measure.pi fun _ => μ) P hP hPP _ _ _ _

end Langlands.KazhdanPatterson
