import Langlands.Covering.KazhdanPatterson.KPComplexArchimedeanSplitIntegral
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerUnfolding
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction

/-!
# The cross ratio of the Eisenstein Whittaker coefficient and the complex Jacquet integrals

Over a totally complex field, let `f` and `f'` be sections of `𝓕₀(ω)` that factor with the same
function `G` on the finite cover and with complex components `F_v(s_v)` and `F'_v(s_v)` taken from
flat families at the complex places. In the range of absolute convergence of the Eisenstein
series, with an additive character that is standard at the complex places, the Whittaker
coefficients `W(E(f_ν))` and the local complex Jacquet integrals satisfy

`W(E(f_ν)) · ∏_v Jac(F'_v(s_v + ν)) = W(E(f'_ν)) · ∏_v Jac(F_v(s_v + ν))`.

This is the identity behind the separation of the complex Whittaker factors in Corollary II.2.4
of Kazhdan and Patterson: the quotient of the global Whittaker coefficient by the product of
the complex Jacquet integrals depends only on the finite part `G`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global.AdelicCoordinateExhaustion
open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.LocalFactor.Archimedean (complexStandardCharacter)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "Place" => NumberField.InfinitePlace K

/-- **The global cross ratio.** For sections `f, f' ∈ 𝓕₀(ω)` factoring with the same finite part
`G` and complex components `F_v(s_v)`, `F'_v(s_v)` from flat families, flat families `F`, `F'`
through `f`, `f'`, a parameter `ν` in the range of convergence and a nontrivial character `ψ`
of `𝔸_K / K` that is standard at the complex places,
`W(E(F ν)) · ∏_v Jac(F'_v(s_v + ν)) = W(E(F' ν)) · ∏_v Jac(F_v(s_v + ν))`. -/
theorem kpBorelWhittakerCoefficient_mul_prod_jacquet_comm [Finite A]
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
    {f f' : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hf' : f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {G : kpFiniteAdelicCover D → ℂ} {k k' : Place → Fin r → ℤ}
    {Fl Fl' : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hFl : ∀ v, IsKPComplexFlatFamily (k v) (Fl v))
    (hFl' : ∀ v, IsKPComplexFlatFamily (k' v) (Fl' v)) (s : Place → Fin r → ℂ)
    (hfac : IsKPComplexSectionFactorization D j f G fun v => Fl v (s v))
    (hfac' : IsKPComplexSectionFactorization D j f' G fun v => Fl' v (s v))
    {F F' : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    (hF' : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f' F')
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1)
    (hψC : ∀ (v : Place) (x : InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (IsTotallyComplex.isComplex v) x)) :
    letI := D.adelicTopology
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (F ν)) 1 *
      ∏ v, kpComplexCoordinateJacquetIntegral (Fl' v (s v + ν)) =
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (F' ν)) 1 *
      ∏ v, kpComplexCoordinateJacquetIntegral (Fl v (s v + ν)) := by
  let := D.adelicTopology
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar (K := K)
  obtain ⟨xb, hxb⟩ :=
    D.coverMap_surjective (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  have hW := (kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ
    μ hμ hω hl hf hF hν ψ hψ hψK hψ1).2
  have hW' := (kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ
    μ hμ hω hl hf' hF' hν ψ hψ hψK hψ1).2
  have hx := kpJacquetIntegral_mul_kpPlaceSetSplitIntegral_comm hOpen hπ hA σ hσ μ hμ.1 hsec hxb
    hfac hfac' ν ψ
    (Set.indicator (integralOutside _ (∅ : Finset (Langlands.Global.FinitePlace K))) 1)
  rw [kpPlaceSetSplitIntegral_kpArchimedeanJacquetFactor μ hμ hsec σ hσ hxb hFl' s ν ψ hψC,
    kpPlaceSetSplitIntegral_kpArchimedeanJacquetFactor μ hμ hsec σ hσ hxb hFl s ν ψ hψC] at hx
  obtain rfl := hF.eq_flatBorelFamily
  obtain rfl := hF'.eq_flatBorelFamily
  have hC : ((((kpSelectedPlaceCovolume K)⁻¹ ^
      Fintype.card (permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) : ℝ)) : ℂ) ≠ 0 :=
    by exact_mod_cast (pow_pos (inv_pos.mpr kpSelectedPlaceCovolume_pos) _).ne'
  rw [hW, hW']
  change kpJacquetIntegral _ μ ψ _ 1 * _ = kpJacquetIntegral _ μ ψ _ 1 * _
  apply mul_left_cancel₀ hC
  linear_combination hx

end Langlands.KazhdanPatterson
