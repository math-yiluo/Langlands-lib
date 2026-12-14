import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.Analysis.Local.QuotientConvolutionKernelProof
import Langlands.Analysis.SmoothIntervalParameterIntegral

/-! # Vanishing of compact periods of convolution on a left quotient -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
universe u v
open MeasureTheory Set Topology
open scoped CompactlySupported ENNReal InnerProductSpace

namespace Langlands.TraceFormula
open Langlands.Global Langlands.QuotientIntegration Langlands.Analysis

/-- Fold the convolution against a continuous invariant function over the discrete
subgroup, and unfold the radical period using the same orbit sum. -/
theorem convolutionPeriod_zero_of_closedEmbedding
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    [LocallyCompactSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsHaarMeasure]
    {N : Type v} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (j : N →* A) (hN : IsClosedEmbedding j)
    (Λ : Subgroup N) (hΛ : IsDiscrete (Λ : Set N))
    [BorelSpace (LeftCosetSpace Λ)] [CompactSpace (LeftCosetSpace Λ)]
    (dn : Measure N) [dn.IsMulLeftInvariant] [dn.IsInvInvariant] [IsFiniteMeasureOnCompacts dn]
    (f : C_c(A, ℂ)) (hf : ∀ a b : A, ∫ n : N, f (a * j n * b) ∂dn = 0)
    (Φ : A → ℂ) (hΦ : Continuous Φ)
    (hΦinv : ∀ (δ : Λ) (b : A), Φ (j (δ : N) * b) = Φ b)
    (x : A) (p : LeftCosetSpace Λ → ℂ)
    (hp : ∀ n : N, p (LeftCosetSpace.mk Λ n) =
      ∫ a, f a * Φ ((j n * x) * a) ∂μ) :
    Integrable p (LeftCosetSpace.discreteQuotientMeasure Λ hΛ dn) ∧
      ∫ q, p q ∂LeftCosetSpace.discreteQuotientMeasure Λ hΛ dn = 0 := by
  let L := Λ.map j
  let latticeEquiv : Λ ≃* L := Λ.equivMapOfInjective j hN.injective
  have hL : IsDiscrete (L : Set A) := hΛ.image hN.isInducing
  let : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp hL
  let : Countable L := LeftCosetSpace.countable_of_isDiscrete L hL
  let : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hΛ
  let : LocallyCompactSpace N := hN.locallyCompactSpace
  let : BorelSpace (LeftCosetSpace L) := LeftCosetSpace.discreteQuotientBorelSpace L hL
  let : T2Space (LeftCosetSpace L) := leftQuotient_t2Space L (L.isClosed_of_isDiscrete hL)
  let : T2Space (LeftCosetSpace Λ) := leftQuotient_t2Space Λ (Λ.isClosed_of_isDiscrete hΛ)
  let ν := LeftCosetSpace.discreteQuotientMeasure L hL μ
  let νN := LeftCosetSpace.discreteQuotientMeasure Λ hΛ dn
  let : IsLocallyFiniteMeasure ν :=
    LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure L hL μ
  let : IsLocallyFiniteMeasure νN :=
    LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure Λ hΛ dn
  have hδ (δ : Λ) : (latticeEquiv δ : A) = j (δ : N) := rfl
  have hΦL (δ : L) (b : A) : Φ ((δ : A) * b) = Φ b := by
    obtain ⟨γ, rfl⟩ := latticeEquiv.surjective δ
    rw [hδ, hΦinv]
  let φ := LeftCosetSpace.lift L Φ hΦL
  have hφ : Continuous φ := LeftCosetSpace.continuous_lift L Φ hΦL hΦ
  have hj (δ : Λ) : j (δ : N) ∈ L := Subgroup.mem_map_of_mem j δ.2
  let orbit := periodOrbitMap L Λ j hj x
  have horbit : Continuous orbit := continuous_periodOrbitMap L Λ j hj
    hN.continuous x
  let θ := ContinuousMulEquiv.refl A
  have hθ (a : A) : θ a ∈ L ↔ a ∈ L := Iff.rfl
  let K (q : LeftCosetSpace Λ) (b : LeftCosetSpace L) : ℂ :=
    twistedQuotientKernel L θ (fun a ha => (hθ a).2 ha) f (orbit q) b * φ b
  have hK : Continuous (Function.uncurry K) :=
    ((continuous_uncurry_twistedQuotientKernel L θ θ.continuous
      (fun a ha => (hθ a).2 ha) f).comp
        ((horbit.comp continuous_fst).prodMk continuous_snd)).mul (hφ.comp continuous_snd)
  have hK_mk (n : N) (b : A) :
      K (LeftCosetSpace.mk Λ n) (LeftCosetSpace.mk L b) =
        (∑' δ : L, f ((j n * x)⁻¹ * δ * b)) * Φ b := rfl
  -- A compact set of lifts of the first quotient bounds the support in the second one.
  obtain ⟨D, hD, hDall⟩ := leftQuotient_exists_isCompact_image Λ
    (Λ.isClosed_of_isDiscrete hΛ) isCompact_univ
  let c (z : N × A) := LeftCosetSpace.mk L ((j z.1 * x) * z.2)
  have hc : Continuous c := (LeftCosetSpace.continuous_mk L).comp
    (((hN.continuous.comp continuous_fst).mul_const x).mul continuous_snd)
  have hKsupport : HasCompactSupport (Function.uncurry K) := by
    apply HasCompactSupport.intro (isCompact_univ.prod ((hD.prod f.hasCompactSupport).image hc))
    rintro ⟨q, b⟩ hb
    have hq : q ∈ leftQuotientMap Λ '' D := by rw [hDall]; exact mem_univ _
    obtain ⟨n, hn, rfl⟩ := hq
    change twistedQuotientKernel L θ (fun a ha => (hθ a).2 ha) f
      (LeftCosetSpace.mk L (j n * x)) b * φ b = 0
    apply mul_eq_zero_of_left
    apply twistedQuotientKernel_mk_eq_zero L θ hθ f (j n * x) b
    rintro ⟨b', ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hb'⟩
    exact hb ⟨mem_univ _, ⟨(n, a), ⟨hn, ha⟩, hb'⟩⟩
  have hKint : Integrable (Function.uncurry K) (νN.prod ν) :=
    hK.integrable_of_hasCompactSupport hKsupport
  -- Left translation of the Haar variable makes the continuous input independent of n.
  have hfold : p = fun q => ∫ b, K q b ∂ν := by
    funext q
    obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
    let k (b : A) := f ((j n * x)⁻¹ * b) * Φ b
    have hkc : Continuous k :=
      (f.continuous.comp (continuous_const.mul continuous_id)).mul hΦ
    have hk : Integrable k μ := hkc.integrable_of_hasCompactSupport
      ((f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft ((j n * x)⁻¹))).mul_right)
    have havg : LeftCosetSpace.automorphize L k = K (LeftCosetSpace.mk Λ n) := by
      funext q
      obtain ⟨b, rfl⟩ := LeftCosetSpace.mk_surjective L q
      rw [LeftCosetSpace.automorphize_mk, hK_mk]
      simp only [k, hΦL, ← mul_assoc, tsum_mul_right]
    have hrow : Continuous (K (LeftCosetSpace.mk Λ n)) :=
      hK.comp (continuous_const.prodMk continuous_id)
    rw [hp]
    calc ∫ a, f a * Φ ((j n * x) * a) ∂μ = ∫ b, k b ∂μ := by
          simpa only [k, inv_mul_cancel_left] using integral_mul_left_eq_self (μ := μ) k (j n * x)
      _ = ∫ b, K (LeftCosetSpace.mk Λ n) b ∂ν := by
        rw [← havg]
        exact LeftCosetSpace.integral_eq_integral_automorphize L μ
          (LeftCosetSpace.isFundamentalDomain L hL μ) hk
          (havg.symm ▸ hrow.aestronglyMeasurable)
  -- Inversion of the lattice index identifies each column with the periodized radical slice.
  have hunfold (q : LeftCosetSpace L) : ∫ r, K r q ∂νN = 0 := by
    obtain ⟨b, rfl⟩ := LeftCosetSpace.mk_surjective L q
    let k (n : N) := f (x⁻¹ * (j n)⁻¹ * b) * Φ b
    let d : A ≃ₜ A := (Homeomorph.inv A).trans
      ((Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight b))
    have hd : IsClosedEmbedding (fun n : N => d (j n)) :=
      d.isClosedEmbedding.comp hN
    have hk : Integrable k dn := by
      apply ((f.continuous.comp hd.continuous).mul continuous_const).integrable_of_hasCompactSupport
      apply HasCompactSupport.intro (hd.isCompact_preimage f.hasCompactSupport)
      intro n hn
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hn) _
    have havg : LeftCosetSpace.automorphize Λ k = fun r => K r (LeftCosetSpace.mk L b) := by
      funext q
      obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Λ q
      rw [LeftCosetSpace.automorphize_mk, hK_mk, ← tsum_mul_right]
      let e : Λ ≃ L := (Equiv.inv Λ).trans latticeEquiv.toEquiv
      rw [← e.tsum_eq (fun δ : L => f ((j n * x)⁻¹ * δ * b) * Φ b)]
      apply tsum_congr
      intro δ
      change k ((δ : N) * n) = f ((j n * x)⁻¹ * (latticeEquiv δ⁻¹ : A) * b) * Φ b
      rw [hδ]
      simp [k, mul_assoc]
    have hcol : Continuous (fun r => K r (LeftCosetSpace.mk L b)) :=
      hK.comp (continuous_id.prodMk continuous_const)
    rw [← havg]
    change (∫ r, LeftCosetSpace.automorphize Λ k r
      ∂LeftCosetSpace.quotientMeasure Λ dn (LeftCosetSpace.fundamentalDomain Λ hΛ)) = 0
    rw [← LeftCosetSpace.integral_eq_integral_automorphize Λ dn
      (LeftCosetSpace.isFundamentalDomain Λ hΛ dn) hk (havg.symm ▸ hcol.aestronglyMeasurable)]
    simp only [k, ← map_inv, integral_mul_const]
    rw [integral_inv_eq_self (fun n : N => f (x⁻¹ * j n * b)) dn, hf, zero_mul]
  rw [hfold]
  exact ⟨hKint.integral_prod_left, (integral_integral_swap hKint).trans
    (by simp_rw [hunfold, integral_zero])⟩

section Quotient
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [μ.IsHaarMeasure]
    (Δ : Subgroup A) (hΔ : IsClosed (Δ : Set A))
    [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [SFinite vol]
    [vol.IsMulRightInvariant] [IsFiniteMeasureOnCompacts vol]
    [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
    {ν : Measure (LeftQuotient Δ)} [IsFiniteMeasureOnCompacts ν]
    (hν : IsCompatible Δ μ vol ν)
    {N : Type v} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (j : N →* A) (Λ : Subgroup N) (hjΛ : ∀ δ : Λ, j δ ∈ Δ)
    (f : C_c(A, ℂ))

local notation "V" => Lp ℂ 2 ν
local notation "X" => LeftCosetSpace Λ
local notation "q" => LeftCosetSpace.mk Δ

include hjΛ in
omit [IsTopologicalGroup A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [BorelSpace A] [μ.IsHaarMeasure] [MeasurableSpace Δ] [BorelSpace Δ]
  [BorelSpace (LeftQuotient Δ)] [IsFiniteMeasureOnCompacts ν] [TopologicalSpace N]
  [IsTopologicalGroup N] in
private theorem periodIntegrand_mk (v : V) (x : A) (n : N) :
    (∫ a, f a * v (q (j (Quotient.out (LeftCosetSpace.mk Λ n)) * x * a)) ∂μ) =
      ∫ a, f a * v (q (j n * x * a)) ∂μ := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  simp only [mul_assoc]
  exact congrArg (fun z => f a * v z)
    (congrArg (periodOrbitMap Δ Λ j hjΛ (x * a)) (Quotient.out_eq (LeftCosetSpace.mk Λ n)))

/-- Period of a pointwise smoothing, using the chosen coset representatives. -/
def quotientConvolutionPeriod [MeasurableSpace X] (τ : Measure X) (x : A) (v : V) : ℂ :=
  ∫ r : X, ∫ a, f a * v (q (j (Quotient.out r) * x * a)) ∂μ ∂τ

include hΔ hν hjΛ in
/-- Continuity in the input vector of a compact period after smoothing. -/
theorem continuous_quotientConvolutionPeriod [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hj : Continuous j) (τ : Measure X) [IsFiniteMeasure τ] (x : A) :
    Continuous (quotientConvolutionPeriod (ν := ν) μ Δ j Λ f τ x) := by
  let p (v : V) (r : X) := ∫ a, f a * v (q (j (Quotient.out r) * x * a)) ∂μ
  obtain ⟨w, hw, hwv, -⟩ := quotientConvolutionKernel Δ hΔ vol μ ν hν f
  have hu : Continuous (Function.uncurry p) := by
    rw [← (IsOpenQuotientMap.id.prodMap (LeftCosetSpace.isOpenQuotientMap_mk Λ)).continuous_comp_iff]
    have he : Function.uncurry p ∘ Prod.map id (LeftCosetSpace.mk Λ) =
        fun z : V × N => inner ℂ (w (j z.2 * x)) z.1 := by
      funext z
      exact (periodIntegrand_mk μ Δ j Λ hjΛ f z.1 x z.2).trans (hwv _ _).2.symm
    rw [he]
    exact (hw.comp ((hj.comp continuous_snd).mul_const x)).inner continuous_fst
  let P (v : V) : C(X, ℂ) := ⟨p v, hu.comp (continuous_const.prodMk continuous_id)⟩
  exact (compactContinuousIntegralCLM τ).continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry P hu)

include hΔ hν in
/-- A continuous representative can be substituted in the convolution at every point. -/
theorem quotientConvolution_toLp (φ : LeftQuotient Δ → ℂ) (hφ : Continuous φ)
    (hm : MemLp φ 2 ν) (x : A) :
    (∫ a, f a * hm.toLp φ (q (x * a)) ∂μ) = ∫ a, f a * φ (q (x * a)) ∂μ := by
  let k : C_c(A, ℂ) := ⟨⟨fun b => star (f (x⁻¹ * b)),
    (f.continuous.comp (continuous_const.mul continuous_id)).star⟩,
    (f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft x⁻¹)).comp_left (star_zero _)⟩
  have he (ψ : LeftQuotient Δ → ℂ) (hc : StronglyMeasurable ψ) (hp : MemLp ψ 2 ν) :
      (∫ a, f a * ψ (q (x * a)) ∂μ) = ∫ r, star (quotientAverage Δ vol k r) * ψ r ∂ν := by
    rw [← (integrable_compact_quotient_unfolding Δ hΔ vol μ ν hν k ψ hc hp).2]
    have hk (a : A) : star (k (x * a)) = f a := by
      change star (star (f (x⁻¹ * (x * a)))) = f a
      rw [inv_mul_cancel_left, star_star]
    simpa only [hk] using! integral_mul_left_eq_self (μ := μ)
      (fun b => star (k b) * ψ (q b)) x
  rw [he _ (Lp.stronglyMeasurable _) (Lp.memLp _), he _ hφ.stronglyMeasurable hm]
  exact integral_congr_ae (hm.coeFn_toLp.mono fun _ hr => congrArg (_ * ·) hr)

include hΔ hν hjΛ in
omit [SecondCountableTopology A] in
/-- The compact period of the pointwise convolution of any quotient `L²` vector
vanishes if all two-sided translates of the test integrate to zero along `j`. -/
theorem quotientConvolutionPeriod_zero [PolishSpace A]
    [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (hj : IsClosedEmbedding j) (hΛ : IsDiscrete (Λ : Set N))
    [BorelSpace X] [CompactSpace X] (dn : Measure N)
    [dn.IsMulLeftInvariant] [dn.IsInvInvariant] [IsFiniteMeasureOnCompacts dn]
    (hf : ∀ a b : A, ∫ n : N, f (a * j n * b) ∂dn = 0) (v : V) (x : A) :
    quotientConvolutionPeriod μ Δ j Λ f (LeftCosetSpace.discreteQuotientMeasure Λ hΛ dn) x v =
      0 := by
  let τ := LeftCosetSpace.discreteQuotientMeasure Λ hΛ dn
  let : LocallyCompactSpace N := hj.locallyCompactSpace
  let : IsLocallyFiniteMeasure τ :=
    LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure Λ hΛ dn
  let : LocallyCompactSpace (LeftQuotient Δ) := leftQuotient_locallyCompactSpace Δ
  let : T2Space (LeftQuotient Δ) := leftQuotient_t2Space Δ hΔ
  let : SecondCountableTopology (LeftQuotient Δ) :=
    (leftQuotient_isOpenQuotientMap Δ).secondCountableTopology
  let D : Set V := {w | ∃ (φ : LeftQuotient Δ → ℂ) (hm : MemLp φ 2 ν),
    Continuous φ ∧ hm.toLp φ = w}
  have hdense : Dense D := by
    intro w
    rw [EMetric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hlt⟩ := exists_between hε
    obtain ⟨φ, -, hdist, hφ, hm⟩ := (Lp.memLp w).exists_hasCompactSupport_eLpNorm_sub_le
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hr.ne'
    refine ⟨hm.toLp φ, ⟨φ, hm, hφ, rfl⟩, ?_⟩
    rw [← Lp.toLp_coeFn w (Lp.memLp w), Lp.edist_toLp_toLp]
    exact hdist.trans_lt hlt
  have hc := continuous_quotientConvolutionPeriod μ Δ hΔ vol hν j Λ hjΛ f hj.continuous τ x
  refine closure_minimal ?_ (isClosed_eq hc (continuous_const (y := (0 : ℂ)))) (hdense v)
  rintro _ ⟨φ, hm, hφ, rfl⟩
  have hinv (δ : Λ) (b : A) : φ (q (j δ * b)) = φ (q b) :=
    congrArg φ (LeftCosetSpace.mk_subgroup_mul Δ ⟨j δ, hjΛ δ⟩ b)
  refine (convolutionPeriod_zero_of_closedEmbedding μ j hj Λ hΛ dn f hf (φ ∘ q)
    (hφ.comp (LeftCosetSpace.continuous_mk Δ)) hinv x _ ?_).2
  intro n
  exact (periodIntegrand_mk μ Δ j Λ hjΛ f (hm.toLp φ) x n).trans
    (quotientConvolution_toLp μ Δ hΔ vol hν f φ hφ hm _)

end Quotient
end Langlands.TraceFormula
