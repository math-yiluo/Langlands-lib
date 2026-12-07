import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalBorelConstantTermLimit
import Langlands.Analysis.Meromorphic.LineJetDivision
import Langlands.Analysis.Meromorphic.IdentityTheorem

/-!
# The principle of the constant term for the Kazhdan–Patterson Eisenstein series, from two inputs

This module states two properties of the continued Eisenstein series `E(g, ω|·|^ν, f_ν)` of
Kazhdan and Patterson and proves that together they imply
`KPEisensteinConstantTermPrincipleStatement`.

* `KPEisensteinLocalRegularizationStatement`: near every point the series becomes holomorphic
  after multiplication by a holomorphic scalar `d`, not identically zero; the derivatives of the
  regularized family along complex lines are smooth metaplectic forms, its Borel constant term is
  holomorphic, and the constant term commutes with these derivatives.
* `KPEisensteinConstantTermDetectionStatement`: a finite combination of such derivatives whose Borel
  constant terms combine to zero is zero.

The proof applies `Langlands.Analysis.Meromorphic.exists_lineJet_division`. See the paired
Markdown.
-/

namespace Langlands.KazhdanPatterson

open Filter Set Metric Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Manifold Topology

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

universe u w

/-- Local regularization of the continued Eisenstein series of Kazhdan and Patterson. With the data
and the defining properties of the continued series `Eis ν f` on the open set `U` as in
`KPEisensteinConstantTermPrincipleStatement`, for every `f ∈ 𝓕₀(ω)` and every point `ν₁` there are
an open neighbourhood `W` of `ν₁`, a scalar `d` holomorphic on `W` and not identically zero near
`ν₁`, and a family `G` such that: `ν ↦ G ν g` is holomorphic on `W` for every `g`;
`d ν * Eis ν f g = G ν g` on `W ∩ U`; for `ν ∈ W` every derivative
`lineJet G ν e j` along a complex line is a smooth metaplectic form; the Borel constant
term of `G ν` is holomorphic in `ν` on `W`; and the Borel constant term of
`lineJet G ν e j` is the corresponding derivative of the Borel constant term of `G`. -/
def KPEisensteinLocalRegularizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ ν₁ : Fin r → ℂ,
        letI := D.adelicTopology
        ∃ W : Set (Fin r → ℂ), IsOpen W ∧ ν₁ ∈ W ∧
        ∃ d : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ d W ∧ (∃ᶠ ν in 𝓝 ν₁, d ν ≠ 0) ∧
        ∃ G : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) ∧
          (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν f g = G ν g) ∧
          (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
            IsKPSmoothMetaplecticForm D σ ε (lineJet G ν e j)) ∧
          (∀ g : D.cocycle.Extension, DifferentiableOn ℂ
            (fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
              (G ν) g) W) ∧
          ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
            borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                (lineJet G ν e j) =
              lineJet
                (fun μ => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
                  (G μ)) ν e j

/-- Detection by the Borel constant term. With the data and the defining properties of the
continued series `Eis ν f` on `U` as in `KPEisensteinConstantTermPrincipleStatement`, let `W` be
open, `d` holomorphic on `W`, and `G` a family with `ν ↦ G ν g` holomorphic on `W`,
`d ν * Eis ν f g = G ν g` on `W ∩ U`, and all derivatives `lineJet G ν e j`, `ν ∈ W`,
smooth metaplectic forms. Then for `ν ∈ W`, a direction `e` and coefficients `b i`, if
`∑ i < N, b i * borelConstantTerm (lineJet G ν e i) g = 0` for every `g`, then
`∑ i < N, b i * lineJet G ν e i g = 0` for every `g`. -/
def KPEisensteinConstantTermDetectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ (W : Set (Fin r → ℂ)) (d : (Fin r → ℂ) → ℂ)
        (G : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
        IsOpen W → DifferentiableOn ℂ d W →
        (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) →
        (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν f g = G ν g) →
        (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
          IsKPSmoothMetaplecticForm D σ ε (lineJet G ν e j)) →
        letI := D.adelicTopology
        ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (N : ℕ) (b : ℕ → ℂ),
          (∀ g : D.cocycle.Extension, ∑ i ∈ Finset.range N, b i *
            borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
              (lineJet G ν e i) g = 0) →
          ∀ g : D.cocycle.Extension, ∑ i ∈ Finset.range N, b i * lineJet G ν e i g = 0

section SmoothForms

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension} {ε : A →* ℂˣ}

omit [CompactSpace (AdeleQuotient K)] [Finite A] in
/-- A scalar multiple of a smooth metaplectic form is a smooth metaplectic form. -/
theorem isKPSmoothMetaplecticForm_const_mul
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    {φ : D.cocycle.Extension → ℂ} (hφ : IsKPSmoothMetaplecticForm D σ ε φ) (b : ℂ) :
    IsKPSmoothMetaplecticForm D σ ε (fun x => b * φ x) := by
  letI := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hφ
  exact ⟨h1.const_smul b, h2.smul b, h3.smul b, h4.smul b, h5.smul b, h6.smul hp b h5,
    h7.smul hp b h5⟩

omit [CompactSpace (AdeleQuotient K)] [Finite A] in
/-- For `0 < r`, a finite combination of smooth metaplectic forms is a smooth metaplectic form. -/
theorem isKPSmoothMetaplecticForm_sum (hr : 0 < r)
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (N : ℕ) (b : ℕ → ℂ) {φ : ℕ → D.cocycle.Extension → ℂ}
    (hφ : ∀ i, IsKPSmoothMetaplecticForm D σ ε (φ i)) :
    IsKPSmoothMetaplecticForm D σ ε (fun x => ∑ i ∈ Finset.range N, b i * φ i x) := by
  letI := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ
  have hmem : (∑ i ∈ Finset.range N, b i • φ i) ∈
      smoothGenuineAutomorphicForms (kpNumberFieldAdelicProjection D) (inl D.cocycle) ε σ hr hp :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i)
  have heq : (fun x => ∑ i ∈ Finset.range N, b i * φ i x) = ∑ i ∈ Finset.range N, b i • φ i := by
    funext x
    simp [Finset.sum_apply]
  rw [heq]
  exact hmem

end SmoothForms

/-- The two inputs imply the principle of the constant term for the continued Eisenstein series of
Kazhdan and Patterson. -/
theorem kpEisensteinConstantTermPrinciple_of_inputs
    (hReg : KPEisensteinLocalRegularizationStatement.{u, w})
    (hDet : KPEisensteinConstantTermDetectionStatement.{u, w}) :
    KPEisensteinConstantTermPrincipleStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer ν₀ a q ha hq
    hqne f hf hct
  letI := D.adelicTopology
  obtain ⟨WA, hWAo, hν₀WA, d, hd, hdne, G, hGd, hGE, hGsm, hGct, hGcomm⟩ :=
    hReg K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf ν₀
  have hdetB := hDet K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf
  obtain ⟨WC, hWC, hctC⟩ := hct
  obtain ⟨hUo, hUd, -, -⟩ := isMeromorphicOn_iff.mp (hmer f hf 1)
  have hEisd : ∀ g, DifferentiableOn ℂ (fun ν => Eis ν f g) U := fun g =>
    (isMeromorphicOn_iff.mp (hmer f hf g)).2.2.1
  -- A ball around `ν₀` on which everything is holomorphic.
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hWAo.mem_nhds hν₀WA) hWC)
      (ha.eventually_analyticAt.and hq.eventually_analyticAt))
  have hW₁o : IsOpen (ball ν₀ R) := isOpen_ball
  have hW₁c : IsPreconnected (ball ν₀ R) := (convex_ball ν₀ R).isPreconnected
  have hW₁A : ball ν₀ R ⊆ WA := fun ν hν => (hRsub hν).1.1
  have hW₁C : ball ν₀ R ⊆ WC := fun ν hν => (hRsub hν).1.2
  have haW : DifferentiableOn ℂ a (ball ν₀ R) := fun ν hν =>
    (hRsub hν).2.1.differentiableAt.differentiableWithinAt
  have hqW : DifferentiableOn ℂ q (ball ν₀ R) := fun ν hν =>
    (hRsub hν).2.2.differentiableAt.differentiableWithinAt
  have hdW : DifferentiableOn ℂ d (ball ν₀ R) := hd.mono hW₁A
  have hdne1 : ∃ s ∈ ball ν₀ R, d s ≠ 0 := by
    obtain ⟨s, hs1, hs2⟩ := (hdne.and_eventually (ball_mem_nhds ν₀ hR)).exists
    exact ⟨s, hs2, hs1⟩
  have hqne1 : ∃ s ∈ ball ν₀ R, q s ≠ 0 := by
    obtain ⟨s, hs1, hs2⟩ := (hqne.and_eventually (ball_mem_nhds ν₀ hR)).exists
    exact ⟨s, hs2, hs1⟩
  have hGfun : ∀ ν ∈ ball ν₀ R ∩ U, G ν = fun g => d ν * Eis ν f g := fun ν hν =>
    funext fun g => (hGE g ν ⟨hW₁A hν.1, hν.2⟩).symm
  -- The points of the ball in `U` where `q` does not vanish are dense in the ball.
  have hSo : IsOpen (ball ν₀ R ∩ U ∩ {s | q s ≠ 0}) :=
    (hqW.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hW₁o.inter hUo)
      isOpen_compl_singleton
  have hSdense : ball ν₀ R ⊆ closure (ball ν₀ R ∩ U ∩ {s | q s ≠ 0}) := by
    intro ν hν
    have h1 : ball ν₀ R ⊆ closure (ball ν₀ R ∩ U) := hUd.open_subset_closure_inter hW₁o
    have h2 : ball ν₀ R ∩ U ⊆ closure ((ball ν₀ R ∩ U) ∩ {s | q s ≠ 0}) :=
      subset_closure_inter_ne_zero hqW hW₁o hW₁c hqne1 (hW₁o.inter hUo) inter_subset_left
    exact closure_minimal h2 isClosed_closure (h1 hν)
  -- Divisibility of the constant term of `a • G` by `q * d`.
  have hctG : ∀ g, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h (ball ν₀ R) ∧
      ∀ μ ∈ ball ν₀ R, a μ * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
        (G μ) g = (fun μ => q μ * d μ) μ * h μ := by
    intro g
    obtain ⟨h, hh, hhe⟩ := hctC g
    refine ⟨h, hh.mono hW₁C, ?_⟩
    have heqS : EqOn
        (fun μ => a μ * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
          (G μ) g)
        (fun μ => q μ * d μ * h μ) (ball ν₀ R ∩ U ∩ {s | q s ≠ 0}) := by
      rintro μ ⟨⟨hμW, hμU⟩, hμq⟩
      have hμq' : q μ ≠ 0 := hμq
      have h1 := hhe μ ⟨hW₁C hμW, hμU⟩ hμq'
      simp only
      rw [hGfun μ ⟨hμW, hμU⟩, borelConstantTerm_const_mul, ← h1]
      field_simp
    exact fun μ hμ => heqS.of_subset_closure
      (haW.mul ((hGct g).mono hW₁A)).continuousOn
      ((hqW.mul hdW).mul (hh.mono hW₁C)).continuousOn
      (fun μ hμ => hμ.1.1) hSdense hμ
  have hpne : ∃ᶠ ν in 𝓝 ν₀, q ν * d ν ≠ 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨s, hs, hsne⟩ := exists_mul_ne_zero_of_isOpen_subset hqW hW₁o hW₁c hqne1 hdW hW₁o
      hW₁c hdne1 (isOpen_interior.inter hW₁o) inter_subset_right inter_subset_right
      ⟨ν₀, mem_interior_iff_mem_nhds.mpr hV, mem_ball_self hR⟩
    exact ⟨s, interior_subset hs.1, hsne⟩
  have hdet : ∀ μ ∈ ball ν₀ R, ∀ e : Fin r → ℂ, ∀ (N : ℕ) (b : ℕ → ℂ),
      (∀ y, ∑ i ∈ Finset.range N, b i * lineJet
        (fun μ => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (G μ))
          μ e i y = 0) →
        ∀ x, ∑ i ∈ Finset.range N, b i * lineJet G μ e i x = 0 := by
    intro μ hμ e N b hsum
    refine hdetB WA d G hWAo hd hGd hGE hGsm μ (hW₁A hμ) e N b fun g => ?_
    rw [← hsum g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hGcomm μ (hW₁A hμ) e i]
  obtain ⟨W, hW, H, hHd, hHeq, e, hHspan⟩ := exists_lineJet_division
    (G := G)
    (Gc := fun μ => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (G μ))
    (a := a) (p := fun μ => q μ * d μ) hW₁o (mem_ball_self hR) (fun g => (hGd g).mono hW₁A)
    (fun g => (hGct g).mono hW₁A) haW (hqW.mul hdW) hpne hdet hctG
  obtain ⟨R', hR', hR'sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (ball_mem_nhds ν₀ hR))
  refine ⟨ball ν₀ R', ball_mem_nhds ν₀ hR', H, fun g => (hHd g).mono fun ν hν => (hR'sub hν).1,
    ?_, ?_⟩
  · intro g
    have hOW₁ : ball ν₀ R' ∩ U ∩ {s | q s ≠ 0} ⊆ ball ν₀ R := fun ν hν => (hR'sub hν.1.1).2
    have hOo : IsOpen (ball ν₀ R' ∩ U ∩ {s | q s ≠ 0}) :=
      ((hqW.continuousOn.mono fun ν hν => (hR'sub hν.1).2)).isOpen_inter_preimage
        (isOpen_ball.inter hUo) isOpen_compl_singleton
    have heq : EqOn (fun ν => a ν / q ν * Eis ν f g) (fun ν => H ν g)
        ((ball ν₀ R' ∩ U ∩ {s | q s ≠ 0}) ∩ {s | d s ≠ 0}) := by
      rintro ν ⟨⟨⟨hνB, hνU⟩, hνq⟩, hνd⟩
      have hνq' : q ν ≠ 0 := hνq
      have hνd' : d ν ≠ 0 := hνd
      have h1 := hHeq ν (hR'sub hνB).1 g
      have h2 := hGE g ν ⟨hW₁A (hR'sub hνB).2, hνU⟩
      simp only at h1 ⊢
      rw [← h2] at h1
      rw [div_mul_eq_mul_div, div_eq_iff hνq']
      apply mul_left_cancel₀ hνd'
      linear_combination -h1
    have hO := subset_closure_inter_ne_zero hdW hW₁o hW₁c hdne1 hOo hOW₁
    intro ν hν hqν
    refine heq.of_subset_closure ?_ ?_ inter_subset_left hO ⟨hν, hqν⟩
    · exact ((haW.continuousOn.mono hOW₁).div (hqW.continuousOn.mono hOW₁)
        fun ν hν => hν.2).mul ((hEisd g).continuousOn.mono fun ν hν => hν.1.2)
    · exact (hHd g).continuousOn.mono fun ν hν => (hR'sub hν.1.1).1
  · intro ν hν
    obtain ⟨N, b, hb⟩ := hHspan ν (hR'sub hν).1
    have hsm : ∀ i, IsKPSmoothMetaplecticForm D σ ε (lineJet G ν e i) := fun i =>
      hGsm ν (hW₁A (hR'sub hν).2) e i
    have hHν : H ν = fun x => ∑ i ∈ Finset.range N, b i * lineJet G ν e i x :=
      funext hb
    rw [hHν]
    rcases Nat.eq_zero_or_pos r with hr0 | hr
    · have he0 : e = 0 := funext fun i => absurd i.2 (by omega)
      have hder : ∀ i, i ≠ 0 → lineJet G ν e i = 0 := by
        intro i hi
        funext x
        rw [he0]
        simp only [lineJet, smul_zero, add_zero, iteratedDeriv_const, ite_eq_right hi,
          Pi.zero_apply]
      have hsum : (fun x => ∑ i ∈ Finset.range N, b i * lineJet G ν e i x) =
          fun x => (if N = 0 then 0 else b 0) * lineJet G ν e 0 x := by
        funext x
        rcases Nat.eq_zero_or_pos N with hN | hN
        · subst hN
          simp
        · rw [ite_eq_right hN.ne', Finset.sum_eq_single 0]
          · intro i _ hi
            rw [hder i hi, Pi.zero_apply, mul_zero]
          · intro h
            exact absurd (Finset.mem_range.mpr hN) h
      rw [hsum]
      exact isKPSmoothMetaplecticForm_const_mul hOpen hπ (hsm 0) _
    · exact isKPSmoothMetaplecticForm_sum hr hOpen hπ N b hsm

end Langlands.KazhdanPatterson
