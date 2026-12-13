import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinLimitEquivarianceKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic
import Langlands.Global.AdeleQuotientCompactProof

/-! # The exceptional residue on compact-finite sections from three analytic inputs -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension} {ε : A →* ℂˣ}

/-- A function holomorphic on a neighbourhood of `0` in `ℂʳ` is analytic at `0`. -/
private theorem analyticAt_zero_of_differentiableOn {H : (Fin r → ℂ) → ℂ}
    {W : Set (Fin r → ℂ)} (hW : W ∈ 𝓝 (0 : Fin r → ℂ)) (hd : DifferentiableOn ℂ H W) :
    AnalyticAt ℂ H 0 := by
  obtain ⟨V, hVW, hVo, h0V⟩ := mem_nhds_iff.mp hW
  exact Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn hVo (hd.mono hVW) h0V

/-- A normalized holomorphic family on an arbitrary set of sections yields a residue there.
Equivariance of its values at zero suffices on pairs belonging to that set. -/
private theorem residueOnSet
    {S : Set (D.cocycle.Extension → ℂ)}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c ω l)
    (hex : IsKPAdelicExceptionalCharacter D c ω)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛc : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin r → ℂ)}
    (hmer : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U)
    (hEq : ∀ C : (Fin r → ℂ) → ℂ, AnalyticAt ℂ C 0 →
      ∀ N : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        (∀ f ∈ S, ∀ g : D.cocycle.Extension,
          ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = N f g ∧
            ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν) →
        ∀ f ∈ S, ∀ h : D.cocycle.Extension,
          Whittaker.rightTranslation ℂ D.cocycle.Extension h f ∈ S →
          N (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
            Whittaker.rightTranslation ℂ D.cocycle.Extension h (N f))
    (hHol : ∀ C : (Fin r → ℂ) → ℂ, AnalyticAt ℂ C 0 →
      (∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
        C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹) →
      ∀ f ∈ S,
        ∃ W ∈ 𝓝 (0 : Fin r → ℂ), ∃ H : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => H ν g) W) ∧
          (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, C ν * Eis ν f g = H ν g) ∧
          ∀ ν ∈ W, IsKPSmoothMetaplecticForm D σ ε (H ν)) :
    (∃ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D S Λ Eis U θ) ∧
      ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D S Λ Eis U θ →
        ∀ f ∈ S,
          IsKPSmoothMetaplecticForm D σ ε (θ f) ∧
          ∀ h : D.cocycle.Extension,
            Whittaker.rightTranslation ℂ D.cocycle.Extension h f ∈ S →
            θ (Whittaker.rightTranslation ℂ D.cocycle.Extension h f) =
              Whittaker.rightTranslation ℂ D.cocycle.Extension h (θ f) := by
  obtain ⟨C, hCa, hC⟩ := hex.exists_analyticAt_normalizingFactor hl hχ hΛc
  have hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛc i j hij).1
  have hN := hHol C hCa hC
  have hpt : ∀ f ∈ S, ∀ g : D.cocycle.Extension,
      ∃ H : (Fin r → ℂ) → ℂ, AnalyticAt ℂ H 0 ∧
        ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ν ∈ U → C ν * Eis ν f g = H ν := by
    intro f hf g
    obtain ⟨W, hW, H, hd, heq, -⟩ := hN f hf
    refine ⟨fun ν => H ν g, analyticAt_zero_of_differentiableOn hW (hd g), ?_⟩
    filter_upwards [hW] with ν hν hνU using heq g ν ⟨hν, hνU⟩
  refine ⟨exists_isKPExceptionalResidue_of_eventually_eq hC fun f hf g => ?_, ?_⟩
  · obtain ⟨H, hHa, hHe⟩ := hpt f hf g
    exact ⟨H, hHa.continuousAt, hHe⟩
  intro θ hθ f hf
  have hUd : Dense U := (hmer f hf 1).2.1
  refine ⟨?_, hEq C hCa θ ?_ f hf⟩
  · obtain ⟨W, hW, H, hd, heq, hsm⟩ := hN f hf
    have hθf : θ f = H 0 := by
      funext g
      refine hθ.eq_of_eventually_eq hΛ hUd hC hf
        (analyticAt_zero_of_differentiableOn hW (hd g)).continuousAt ?_
      filter_upwards [hW] with ν hν hνU using heq g ν ⟨hν, hνU⟩
    rw [hθf]
    exact hsm 0 (mem_of_mem_nhds hW)
  · intro f₁ hf₁ g
    obtain ⟨H, hHa, hHeq⟩ := hpt f₁ hf₁ g
    exact ⟨H, hHa, (hθ.eq_of_eventually_eq hΛ hUd hC hf₁ hHa.continuousAt hHeq).symm, hHeq⟩

/-- Apply the principle with denominator one and use equivariance at zero. -/
theorem kpExceptionalResidueKFiniteStatement_of_inputs
    (hE : KPEisensteinLimitEquivarianceKFiniteStatement.{u})
    (hCT : KPExceptionalConstantTermHolomorphyKFiniteStatement.{u})
    (hP : KPEisensteinConstantTermPrincipleKFiniteStatement.{u, u}) :
    KPExceptionalResidueKFiniteStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have hK : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  intro ω l hω hl hex χ hχ Λ hΛ Eis U S hEis hmer
  refine residueOnSet hl hex hχ hΛ hmer ?_ ?_
  · intro C hCa θ hN f hf h hfh
    have hpos : ∀ i j : Fin r, i < j →
        l j + ((0 : Fin r → ℂ) j).re < l i + ((0 : Fin r → ℂ) i).re := by
      intro i j hij
      have hgap := hex.natCast_mul_sub_eq hl hij.le
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      have hji : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
      simp only [Pi.zero_apply, Complex.zero_re, add_zero]
      nlinarith
    let p := kpNumberFieldAdelicProjection
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    refine hE K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl
      Eis U hEis hmer 0 hpos C hCa θ hN f hf _ hfh h (flatBorelFamily p f)
      (flatBorelFamily p (Whittaker.rightTranslation ℂ _ h f))
      (isFlatBorelFamily_flatBorelFamily p f)
      (isFlatBorelFamily_flatBorelFamily p _) ?_
    simp only [flatBorelFamily_zero]
  intro C hCa hC f hf
  have hct := hCT K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl hex χ hχ Λ hΛ
    Eis U hEis hmer C hCa hC f hf
  obtain ⟨W, hW, H, hd, heq, hsm⟩ := hP K n r (rootsOfUnity n K) _ c hOpen hπ _ _ _ ε ω l hω hl
    Eis U hEis hmer 0 C (fun _ => 1) hCa analyticAt_const
    (Frequently.of_forall fun _ => one_ne_zero) f hf (by
      obtain ⟨W, hW, hWH⟩ := hct
      refine ⟨W, hW, fun g => ?_⟩
      obtain ⟨h, hh, hhe⟩ := hWH g
      exact ⟨h, hh, fun ν hν _ => by rw [div_one]; exact hhe ν hν⟩)
  exact ⟨W, hW, H, hd, fun g ν hν => by simpa using heq g ν hν one_ne_zero, hsm⟩

/-- The compact-finite residue assertion follows from equivariance of normalized limits,
holomorphy of the normalized Borel constant term and the constant-term principle, all on
the compact-finite section domain. -/
def KPExceptionalResidueKFiniteFromInputs : Prop :=
  KPEisensteinLimitEquivarianceKFiniteStatement.{u} →
  KPExceptionalConstantTermHolomorphyKFiniteStatement.{u} →
  KPEisensteinConstantTermPrincipleKFiniteStatement.{u, u} →
  KPExceptionalResidueKFiniteStatement.{u}

theorem kpExceptionalResidueKFiniteFromInputs : KPExceptionalResidueKFiniteFromInputs.{u} :=
  fun hE hCT hP => kpExceptionalResidueKFiniteStatement_of_inputs hE hCT hP

end Langlands.KazhdanPatterson
