import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingFactor
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.GenuineBorelHolomorphicAverage

/-!
# A residue at an exceptional point with vanishing Borel constant term vanishes

At an exceptional quasicharacter `ω` of Kazhdan and Patterson (*Metaplectic forms*, §II.1,
p. 114), let `θ(·, f)` be the residue of the Eisenstein series, normalized by the product of the
completed L-functions of the root characters. This module proves that if the constant term of
`θ(·, f)` along the Borel subgroup vanishes, then `θ(·, f)` vanishes. The proposition
`KPExceptionalResidueConstantTermDetection` takes as hypotheses the holomorphy of the normalized
constant term at the exceptional point (`KPExceptionalConstantTermHolomorphyProperties`), the local
regularization of the continued Eisenstein series (`KPEisensteinLocalRegularizationStatement`) and
the detection of finite combinations of its derivatives by their Borel constant terms
(`KPEisensteinConstantTermDetectionStatement`); `kpExceptionalResidueConstantTermDetection` proves
it.

The proof divides the regularized family by the regularizing scalar with
`Langlands.Analysis.Meromorphic.exists_lineJet_division`, which writes `θ(·, f)` as a finite
combination of derivatives of the regularized family along a complex line. The Borel constant
term is linear on continuous functions invariant under the rational upper unitriangular matrices
(`borelConstantTerm_sum_mul`), so the detection hypothesis applies.
-/

namespace Langlands.KazhdanPatterson

open Filter Set Metric _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section ConstantTerm

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] [ContinuousMul E] [CompactSpace (AdeleQuotient K)]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- For a continuous compatible lift `l` of the adelic upper unitriangular group that agrees with
the rational splitting, and a covolume-one Haar measure on `𝔸_K`, the Borel constant term of a
finite combination `∑ i < N, b i * φ i` of continuous functions left invariant under the rational
upper unitriangular matrices is the same combination of their Borel constant terms. -/
theorem borelConstantTerm_sum_mul (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
    (hlrat : ∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val)
    (N : ℕ) (b : ℕ → ℂ) (φ : ℕ → E → ℂ) (hφc : ∀ i, Continuous (φ i))
    (hφ : ∀ i (a : upperUnipotent r K) (x : E), φ i (l (rationalUpperUnipotent a) * x) = φ i x)
    (g : E) :
    borelConstantTerm U (fun x => ∑ i ∈ Finset.range N, b i * φ i x) g =
      ∑ i ∈ Finset.range N, b i * borelConstantTerm U (φ i) g := by
  let Φ : ℕ → C(E, ℂ) := fun i => ⟨φ i, hφc i⟩
  let Ψ : C(E, ℂ) := ∑ i ∈ Finset.range N, b i • Φ i
  have hΨ : ⇑Ψ = fun x => ∑ i ∈ Finset.range N, b i * φ i x := by
    funext x
    simp [Ψ, Φ]
  have hΨinv : ∀ (a : upperUnipotent r K) (x : E),
      Ψ (l (rationalUpperUnipotent a) * x) = Ψ x := by
    intro a x
    rw [hΨ]
    simp only [hφ]
  rw [← hΨ, borelConstantTerm_eq_borelDomainAverage U μ hμ l hc hl hlrat Ψ hΨinv g]
  simp only [Ψ, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← borelConstantTerm_eq_borelDomainAverage U μ hμ l hc hl hlrat (Φ i) (hφ i) g]
  rfl

end ConstantTerm

section Cover

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ}
  [NeZero n] {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- Detection of the exceptional residue by its Borel constant term, for the cover given by `D`
with the lift `σ` of the rational points. Assume the holomorphy of the normalized constant term at
the exceptional points (`KPExceptionalConstantTermHolomorphyProperties`), the local regularization
of the continued Eisenstein series (`KPEisensteinLocalRegularizationStatement`) and the detection
of finite combinations of derivatives of the regularized series by their Borel constant terms
(`KPEisensteinConstantTermDetectionStatement`). Let `ω` be an exceptional quasicharacter extending
`ε` with real exponent `l`, root characters `χ i j` and completed L-functions `Λ i j`, and let
`Eis ν f` and the open set `U` satisfy the defining properties of the continued Eisenstein series.
Then for every residue `θ` of `Eis` (as in `IsKPExceptionalResidue`) and every `f ∈ 𝓕₀(ω)`, if
the Borel constant term of `θ f` vanishes, then `θ f = 0`. -/
def KPExceptionalResidueConstantTermDetection : Prop :=
  KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε →
  KPEisensteinLocalRegularizationStatement.{u, w} →
  KPEisensteinConstantTermDetectionStatement.{u, w} →
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
        IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          (letI := D.adelicTopology
           borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (θ f) = 0) →
          θ f = 0

theorem kpExceptionalResidueConstantTermDetection :
    KPExceptionalResidueConstantTermDetection D c hOpen hπ hA σ hσ ε := by
  intro hctH hReg hDet ω l hEisC hl hω χ hχ Λ hΛ Eis U hdom hmer θ hθ f hf hct0
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  obtain ⟨Lb, hLc, hLb, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  -- The analytic reciprocal `C` of the product of the `Λ i j` near `0`.
  obtain ⟨C, hCa, hCeq⟩ := hω.exists_analyticAt_normalizingFactor hl hχ hΛ
  obtain ⟨WC, hWC, hctC⟩ := hctH ω l hEisC hl hω χ hχ Λ hΛ Eis U hdom hmer C hCa hCeq f hf
  -- The regularization `d · Eis = G` near `0`.
  obtain ⟨WA, hWAo, h0WA, d, hd, hdne, G, hGd, hGE, hGsm, hGct, hGcomm⟩ :=
    hReg K n r A D c hOpen hπ hA σ hσ ε ω l hEisC hl Eis U hdom hmer f hf 0
  have hdetB := hDet K n r A D c hOpen hπ hA σ hσ ε ω l hEisC hl Eis U hdom hmer f hf
  obtain ⟨hUo, hUd, -, -⟩ := isMeromorphicOn_iff.mp (hmer f hf 1)
  -- A ball around `0` on which `C` is holomorphic and the regularization and the constant term
  -- holomorphy apply.
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hWAo.mem_nhds h0WA) hWC) hCa.eventually_analyticAt)
  have hBWA : ball (0 : Fin r → ℂ) R ⊆ WA := fun ν hν => (hRsub hν).1.1
  have hBWC : ball (0 : Fin r → ℂ) R ⊆ WC := fun ν hν => (hRsub hν).1.2
  have hCW : DifferentiableOn ℂ C (ball 0 R) := fun ν hν =>
    (hRsub hν).2.differentiableAt.differentiableWithinAt
  have hdW : DifferentiableOn ℂ d (ball 0 R) := hd.mono hBWA
  have hdne1 : ∃ s ∈ ball (0 : Fin r → ℂ) R, d s ≠ 0 := by
    obtain ⟨s, hs1, hs2⟩ := (hdne.and_eventually (ball_mem_nhds 0 hR)).exists
    exact ⟨s, hs2, hs1⟩
  have hGfun : ∀ ν ∈ ball (0 : Fin r → ℂ) R ∩ U, G ν = fun g => d ν * Eis ν f g := fun ν hν =>
    funext fun g => (hGE g ν ⟨hBWA hν.1, hν.2⟩).symm
  -- `C` times the constant term of `G` is divisible by `d`.
  have hctG : ∀ g, ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      ∀ ν ∈ ball (0 : Fin r → ℂ) R,
        C ν * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (G ν) g =
          d ν * h ν := by
    intro g
    obtain ⟨Hc, hHc, hHce⟩ := hctC g
    refine ⟨Hc, hHc.mono hBWC, fun ν hν => ?_⟩
    have heqS : EqOn
        (fun ν => C ν * borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
          (G ν) g)
        (fun ν => d ν * Hc ν) (ball 0 R ∩ U) := by
      rintro ν ⟨hνB, hνU⟩
      simp only
      rw [hGfun ν ⟨hνB, hνU⟩, borelConstantTerm_const_mul, ← hHce ν ⟨hBWC hνB, hνU⟩]
      ring
    exact heqS.of_subset_closure (hCW.mul ((hGct g).mono hBWA)).continuousOn
      (hdW.mul (hHc.mono hBWC)).continuousOn inter_subset_left
      (hUd.open_subset_closure_inter isOpen_ball) hν
  have hdet : ∀ ν ∈ ball (0 : Fin r → ℂ) R, ∀ e : Fin r → ℂ, ∀ (N : ℕ) (b : ℕ → ℂ),
      (∀ y, ∑ i ∈ Finset.range N, b i * lineJet
        (fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (G ν))
          ν e i y = 0) →
        ∀ x, ∑ i ∈ Finset.range N, b i * lineJet G ν e i x = 0 := by
    intro ν hν e N b hsum
    refine hdetB WA d G hWAo hd hGd hGE hGsm ν (hBWA hν) e N b fun g => ?_
    rw [← hsum g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hGcomm ν (hBWA hν) e i]
  -- Division along lines: `d · H = C · G`, with `H ν` a combination of derivatives of `G`.
  obtain ⟨W, hW, H, hHd, hHeq, e, hHspan⟩ := exists_lineJet_division
    (G := G)
    (Gc := fun ν => borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (G ν))
    (a := C) (p := d) isOpen_ball (mem_ball_self hR) (fun g => (hGd g).mono hBWA)
    (fun g => (hGct g).mono hBWA) hCW hdW hdne hdet hctG
  -- `θ f` is `H 0`: both are limits along the points of `U` near `0` where every `Λ i j` is
  -- analytic and `d` does not vanish.
  obtain ⟨R', hR', hR'sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hW (ball_mem_nhds (0 : Fin r → ℂ) hR)) hCeq)
  have hAno : IsOpen
      {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} := by
    simpa only [zero_add] using isOpen_setOf_forall_analyticAt_affine n 0 Λ
  have hAnd : Dense
      {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} := by
    simpa only [zero_add] using dense_setOf_forall_analyticAt_affine n 0 hΛm
  set O : Set (Fin r → ℂ) := ball 0 R' ∩
    (U ∩ {ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))}) with hO
  have hOo : IsOpen O := isOpen_ball.inter (hUo.inter hAno)
  have hOB : O ⊆ ball 0 R := fun ν hν => (hR'sub hν.1).1.2
  have h0O : (0 : Fin r → ℂ) ∈ closure O :=
    (hUd.inter_of_isOpen_left hAnd hUo).open_subset_closure_inter isOpen_ball
      (mem_ball_self hR')
  have hOd : O ⊆ closure (O ∩ {s | d s ≠ 0}) :=
    subset_closure_inter_ne_zero hdW isOpen_ball (convex_ball _ _).isPreconnected hdne1 hOo hOB
  have hSne : (𝓝[O ∩ {s | d s ≠ 0}] (0 : Fin r → ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_minimal hOd isClosed_closure h0O)
  have h0W : (0 : Fin r → ℂ) ∈ W := (hR'sub (mem_ball_self hR')).1.1
  have hθH : θ f = H 0 := by
    funext x
    have h1 := (hθ f hf x).mono_left
      (nhdsWithin_mono (0 : Fin r → ℂ) (s := O ∩ {s | d s ≠ 0}) fun ν hν => hν.1.2)
    have h2 : Tendsto (fun ν => H ν x) (𝓝[O ∩ {s | d s ≠ 0}] 0) (𝓝 (H 0 x)) :=
      ((hHd x).continuousOn.continuousAt hW).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with ν hν
    obtain ⟨⟨hνB', hνU, hνAn⟩, hνd⟩ := hν
    obtain ⟨⟨hνW, hνB⟩, hνC⟩ := hR'sub hνB'
    have h3 := hHeq ν hνW x
    rw [← hGE x ν ⟨hBWA hνB, hνU⟩, hνC hνAn] at h3
    refine mul_left_cancel₀ (a := d ν) hνd ?_
    rw [h3]
    ring
  -- The detection hypothesis applies to the combination `H 0`.
  obtain ⟨N, b, hb⟩ := hHspan 0 h0W
  have hsm : ∀ i, IsKPSmoothMetaplecticForm D σ ε (lineJet G 0 e i) := fun i =>
    hGsm 0 h0WA e i
  have hcti : ∀ g, ∑ i ∈ Finset.range N, b i *
      borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
        (lineJet G 0 e i) g = 0 := by
    intro g
    rw [← borelConstantTerm_sum_mul (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ hμ
      Lb hLc hLb hLrat N b (fun i => lineJet G 0 e i) (fun i => (hsm i).1)
      (fun i a x => by rw [hLrat]; exact (hsm i).2.2.1 a.val x) g]
    have hH0 : (fun x => ∑ i ∈ Finset.range N, b i * lineJet G 0 e i x) = θ f := by
      rw [hθH]
      exact (funext hb).symm
    rw [hH0, hct0]
    rfl
  have hzero := hdetB WA d G hWAo hd hGd hGE hGsm 0 h0WA e N b hcti
  funext x
  rw [hθH, hb x]
  exact hzero x

end Cover

end Langlands.KazhdanPatterson
