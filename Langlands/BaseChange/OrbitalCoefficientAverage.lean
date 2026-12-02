import Langlands.BaseChange.CentralQuotientConjugation
import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.EllipticOrbitalCoefficientContinuityStatement
import Langlands.BaseChange.EllipticOrbitalCoefficientStatement
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TraceCoefficientFamily
import Langlands.JacquetLanglands.LocalCharacter
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orbital integrals of matrix coefficients from local bounds and continuity

Let `π` be an admissible representation with formal degree `d` for a measure `μ` on the
central quotient `G / Z`. Averaging a matrix coefficient of the integrated operator `π(f)`
over the conjugates by `G / Z` gives `d⁻¹ ℓ(v) Θ_π(f)` (Clozel 1991, §3, Lemma 2). If the
absolute orbital integrals `∫_{G/Z} |ℓ(π(g x g⁻¹) v)|` are bounded for `x` near `γ`, Fubini's
theorem turns this into `ℓ(v) Θ_π(f) = d ∫ f(x) O(x) dx` for test functions `f` supported near
`γ`, where `O(x) = ∫_{G/Z} ℓ(π(g x g⁻¹) v)`. If `Θ_π` has the local value `c` at `γ` and `O` is
continuous at `γ`, shrinking `f` to indicator functions of small compact open neighbourhoods of
`γ` gives `O(γ) = d⁻¹ ℓ(v) c`.
-/

open Filter Topology

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory
open scoped BigOperators ENNReal

universe u uG uV

section Conjugation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A finite bound on the absolute orbital integrals `∫_{G/Z} |c(q x q⁻¹)|` at the points `x`
where `f` does not vanish makes the kernel `(q, x) ↦ f(x) c(q x q⁻¹)` integrable on the
product, as Fubini's theorem requires. -/
theorem integrable_centralConjugationKernel_of_bound [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ Subgroup.center G)]
    [BorelSpace (G ⧸ Subgroup.center G)]
    (μ : Measure (G ⧸ Subgroup.center G)) [SFinite μ] (μG : Measure G) [SFinite μG]
    {f c : G → ℂ} (hf : Continuous f) (hfi : Integrable f μG) (hc : Continuous c)
    {B : ℝ≥0∞} (hB : B < ∞)
    (hbound : ∀ x, f x ≠ 0 → (∫⁻ q, ‖c (q.out * x * q.out⁻¹)‖ₑ ∂μ) ≤ B) :
    Integrable (fun p : (G ⧸ Subgroup.center G) × G => f p.2 * c (p.1.out * p.2 * p.1.out⁻¹))
      (μ.prod μG) := by
  let Q := G ⧸ Subgroup.center G
  have : SecondCountableTopology Q :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  let K (p : Q × G) := f p.2 * c (p.1.out * p.2 * p.1.out⁻¹)
  have hK : Measurable K := ((hf.comp continuous_snd).mul
    (hc.comp continuous_centralQuotient_out_conj)).measurable
  refine ⟨hK.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  calc
    ∫⁻ p, ‖K p‖ₑ ∂(μ.prod μG) = ∫⁻ x, ∫⁻ q, ‖K (q, x)‖ₑ ∂μ ∂μG :=
      lintegral_prod_symm' _ hK.enorm
    _ ≤ ∫⁻ x, ‖f x‖ₑ * B ∂μG := by
      refine lintegral_mono fun x => ?_
      simp only [K, enorm_mul, lintegral_const_mul' _ _ enorm_ne_top]
      by_cases hx : f x = 0
      · simp [hx]
      · exact mul_le_mul_of_nonneg_left (hbound x hx) bot_le
    _ = (∫⁻ x, ‖f x‖ₑ ∂μG) * B :=
      lintegral_mul_const B hf.measurable.enorm
    _ < ∞ := ENNReal.mul_lt_top (hasFiniteIntegral_iff_enorm.mp hfi.2) hB

end Conjugation

section TraceAverage

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (G ⧸ Subgroup.center G)]
  (μ : Measure (G ⧸ Subgroup.center G))
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
  (hπ : IsAdmissible π) {d : ℝ} (hd : IsCentralFormalDegree μ π d)

include hd in
/-- Clozel's Lemma 2: the coefficient `gZ ↦ ℓ(π(g) π(f) π(g)⁻¹ v)` of the conjugates of the
integrated operator `π(f)` is integrable on `G / Z` with integral `d⁻¹ ℓ(v) Θ_π(f)`. The
operator `π(f)` has finite rank; on a basis `bᵢ` of its target space of fixed vectors with
coordinate functionals `Lᵢ`, the coefficient is `∑ᵢ ℓ(π(g) bᵢ) Lᵢ(π(g⁻¹) v)` and the Schur
orthogonality relations of `IsCentralFormalDegree` integrate each term. -/
theorem exists_integrable_conjugatedTraceCoefficient
    (f : SchwartzBruhat G) (v : V) (ℓ : SmoothDual π) :
    ∃ P : G ⧸ Subgroup.center G → ℂ,
      (∀ g : G, P (QuotientGroup.mk g) =
        ∫ x, f x * ℓ.val (π (g * x * g⁻¹) v) ∂μG) ∧
      Integrable P μ ∧
      (∫ q, P q ∂μ) = (d : ℂ)⁻¹ * ℓ.val v * Character.distribution μG π hπ f := by
  classical
  obtain ⟨K, _, hK, hbi⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  have hf := hbi f (Finset.mem_singleton_self f)
  let H : HarishChandraSchwartz.CompactOpenSubgroup G := ⟨K, hK⟩
  let S := Hecke.integratedActionToFixed μG π hπ.1 hf
  let := hπ.2 K
  let b := Module.finBasis ℂ (fixedVectors π K.toSubgroup)
  let L (i : Fin (Module.finrank ℂ (fixedVectors π K.toSubgroup))) : SmoothDual π :=
    HarishChandraSchwartz.fixedFunctional π hπ.1 H
      ((b.coord i).comp (S.comp (fixedVectors π K.toSubgroup).subtype))
  have hS (y : V) : S (Compact.averageMap π hπ.1 K hK y) = S y := by
    apply Jacquet.map_averageMap_of_forall_eq
    intro k
    apply Subtype.ext
    simp only [S, Hecke.integratedActionToFixed_apply,
      Character.integratedAction_right_input]
    congr 2
    ext x
    rw [Hecke.TestFunction.rightTranslate_apply]
    exact hf.2 k⁻¹ x
  have hL (i) (y : V) : (L i).val y = b.coord i (S y) := by
    change b.coord i (S (Compact.averageMap π hπ.1 K hK y)) = _
    rw [hS]
  have hsum (y : V) : ∑ i, (L i).val y • (b i : V) =
      Hecke.integratedAction μG π hπ.1 f y := by
    change _ = (S y : V)
    simp_rw [hL]
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.coord_apply] using
      congrArg (fun w : fixedVectors π K.toSubgroup => (w : V)) (b.sum_repr (S y))
  have htrace : ∑ i, (L i).val (b i) = Character.distribution μG π hπ f := by
    rw [Character.distribution_eq_fixedVectors μG π hπ K hf]
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, hL, S]
  have hs := fun i => hd.2 (b i : V) v ℓ (L i)
  choose s hsmk hsint hsval using hs
  refine ⟨fun q => ∑ i, s i q, ?_, integrable_finsetSum _ (fun i _ => hsint i), ?_⟩
  · intro g
    calc
      ∑ i, s i (QuotientGroup.mk g) =
          ℓ.val (π g (Hecke.integratedAction μG π hπ.1 f (π g⁻¹ v))) := by
        rw [← hsum (π g⁻¹ v), map_sum, map_sum]
        simp only [hsmk, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by
        simp only [map_mul, Module.End.mul_apply]
        exact Hecke.integratedAction_dual μG π hπ.1 f (π g⁻¹ v) (ℓ.val.comp (π g))
  · rw [integral_finsetSum _ (fun i _ => hsint i)]
    simp_rw [hsval]
    rw [← htrace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

include hd in
/-- With an integrable kernel on `G / Z × G`, Fubini's theorem turns
`exists_integrable_conjugatedTraceCoefficient` into
`ℓ(v) Θ_π(f) = d ∫_G f(x) ∫_{G/Z} ℓ(π(q x q⁻¹) v) dq dx`. -/
theorem distribution_eq_integral_conjugatedCoefficient [SFinite μ] [SFinite μG]
    (f : SchwartzBruhat G) (v : V) (ℓ : SmoothDual π)
    (hint : Integrable (fun p : (G ⧸ Subgroup.center G) × G =>
      f p.2 * ℓ.val (π (p.1.out * p.2 * p.1.out⁻¹) v)) (μ.prod μG)) :
    ℓ.val v * Character.distribution μG π hπ f =
      (d : ℂ) * ∫ x, f x * (∫ q, ℓ.val (π (q.out * x * q.out⁻¹) v) ∂μ) ∂μG := by
  obtain ⟨P, hP, _, havg⟩ := exists_integrable_conjugatedTraceCoefficient μ μG hπ hd f v ℓ
  have hPout (q : G ⧸ Subgroup.center G) :
      P q = ∫ x, f x * ℓ.val (π (q.out * x * q.out⁻¹) v) ∂μG :=
    (congrArg P (Quotient.out_eq q)).symm.trans (hP q.out)
  have hswap := integral_integral_swap
    (f := fun (q : G ⧸ Subgroup.center G) x => f x * ℓ.val (π (q.out * x * q.out⁻¹) v)) hint
  simp_rw [← hPout, integral_const_mul] at hswap
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.1.ne'
  simpa only [← mul_assoc, mul_inv_cancel₀ hd0, one_mul] using
    congrArg ((d : ℂ) * ·) (havg.symm.trans hswap)

include hd in
/-- **Orbital integral of a coefficient at a point of continuity.** Let `o x` be the function
`gZ ↦ ℓ(π(g x g⁻¹) v)` on `G / Z` and `O(x) = ∫_{G/Z} o x`. Suppose the character of `π` has
the local value `c` at `γ`, the absolute orbital integrals `∫ |o x|` are bounded on an open
neighbourhood `U` of `γ`, and `O` is continuous at `γ`. Then `O(γ) = d⁻¹ ℓ(v) c`. -/
theorem integral_orbitalCoefficient_eq_of_tendsto [SecondCountableTopology G]
    [BorelSpace (G ⧸ Subgroup.center G)] [SFinite μ]
    (v : V) (ℓ : SmoothDual π) {γ : G} {c : ℂ}
    (hc : HasLocalValue μG (Character.distribution μG π hπ) γ c)
    (o : G → G ⧸ Subgroup.center G → ℂ)
    (ho : ∀ x g : G, o x (QuotientGroup.mk g) = ℓ.val (π (g * x * g⁻¹) v))
    {U : Set G} (hU : IsOpen U) (hγU : γ ∈ U) {B : ℝ}
    (hB : ∀ x ∈ U, Integrable (o x) μ ∧ ∫ q, ‖o x q‖ ∂μ ≤ B)
    (hcont : Tendsto (fun x => ∫ q, o x q ∂μ) (𝓝 γ) (𝓝 (∫ q, o γ q ∂μ))) :
    ∫ q, o γ q ∂μ = (d : ℂ)⁻¹ * ℓ.val v * c := by
  classical
  have hout (x : G) (q : G ⧸ Subgroup.center G) :
      o x q = ℓ.val (π (q.out * x * q.out⁻¹) v) := by
    conv_lhs => rw [← Quotient.out_eq q]
    exact ho x q.out
  set O : G → ℂ := fun x => ∫ q, o x q ∂μ with hOdef
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.1.ne'
  have hcoef : Continuous fun y : G => ℓ.val (π y v) :=
    ((Hecke.orbitMap_locallyConstant π (hπ.1 v)).comp ℓ.val).continuous
  obtain ⟨N, hN, hγN, hNval⟩ := hc
  apply eq_of_forall_dist_le
  intro ε hε
  have hS : ∀ᶠ x in 𝓝 γ, dist (O x) (O γ) < ε := (Metric.tendsto_nhds.mp hcont) ε hε
  have hmem : ({x | dist (O x) (O γ) < ε} ∩ U) ∩ N ∈ 𝓝 γ :=
    inter_mem (inter_mem hS (hU.mem_nhds hγU)) (hN.mem_nhds hγN)
  obtain ⟨W, hWsub, hWopen, hγW⟩ := mem_nhds_iff.mp hmem
  obtain ⟨K, hKc, hKo, hγK, hKW⟩ := exists_isCompact_isClopen_subset hWopen hγW
  let f := Hecke.TestFunction.characteristic hKo hKc
  have hsupp : Function.support (f : G → ℂ) = K :=
    Hecke.TestFunction.support_characteristic hKo hKc
  have hKsub : ∀ x ∈ K, (dist (O x) (O γ) < ε ∧ x ∈ U) ∧ x ∈ N :=
    fun x hx => hWsub (hKW hx)
  have hfi : Integrable (f : G → ℂ) μG :=
    (SchwartzBruhat.continuous f).integrable_of_hasCompactSupport
      (SchwartzBruhat.hasCompactSupport f)
  -- the kernel `(q, x) ↦ f(x) ℓ(π(q x q⁻¹) v)` is integrable on the product
  have hint : Integrable (fun p : (G ⧸ Subgroup.center G) × G =>
      f p.2 * ℓ.val (π (p.1.out * p.2 * p.1.out⁻¹) v)) (μ.prod μG) := by
    refine integrable_centralConjugationKernel_of_bound μ μG (SchwartzBruhat.continuous f)
      hfi hcoef (B := ENNReal.ofReal B) ENNReal.ofReal_lt_top ?_
    intro x hx
    have hxK : x ∈ K := hsupp ▸ hx
    obtain ⟨hxi, hxB⟩ := hB x (hKsub x hxK).1.2
    have he : (fun q : G ⧸ Subgroup.center G => ‖ℓ.val (π (q.out * x * q.out⁻¹) v)‖ₑ) =
        fun q => ‖o x q‖ₑ := by
      funext q
      rw [hout]
    simp only [he]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hxi]
    exact ENNReal.ofReal_le_ofReal hxB
  have hid := distribution_eq_integral_conjugatedCoefficient μ μG hπ hd f v ℓ hint
  have hOx (x : G) : (∫ q, ℓ.val (π (q.out * x * q.out⁻¹) v) ∂μ) = O x := by
    simp only [hOdef, hout]
  simp only [hOx] at hid
  -- the measure of `K`
  have hKmeas : MeasurableSet K := hKo.isClosed.measurableSet
  have hKfin : μG K ≠ ∞ := hKc.measure_lt_top.ne
  set m : ℝ := μG.real K with hmdef
  have hmpos : 0 < m := ENNReal.toReal_pos (hKo.isOpen.measure_pos μG ⟨γ, hγK⟩).ne' hKfin
  have hfint : ∫ y, f y ∂μG = (m : ℂ) := by
    change ∫ y, K.indicator (fun _ => (1 : ℂ)) y ∂μG = _
    rw [integral_indicator_const _ hKmeas]
    simp [hmdef]
  have hΘ : Character.distribution μG π hπ f = c * (m : ℂ) := by
    rw [hNval f (by rw [hsupp]; exact fun x hx => (hKsub x hx).2), hfint]
  -- integrability of `f O`
  have hfO : Integrable (fun x => f x * O x) μG := by
    have h := hint.integral_prod_right
    simp only [integral_const_mul, hOx] at h
    exact h
  -- the average of `O - O(γ)` over `K`
  have hdiff : ∫ x, f x * (O x - O γ) ∂μG = ((d : ℂ)⁻¹ * ℓ.val v * c - O γ) * m := by
    have h1 : ∫ x, f x * O x ∂μG = (d : ℂ)⁻¹ * ℓ.val v * c * m := by
      rw [hΘ] at hid
      field_simp
      linear_combination hid.symm
    simp_rw [mul_sub]
    rw [integral_sub hfO (hfi.mul_const (O γ)), integral_mul_const, h1, hfint]
    ring
  have hbound : ‖∫ x, f x * (O x - O γ) ∂μG‖ ≤ ε * m := by
    have hgi : Integrable (K.indicator fun _ => ε) μG :=
      (integrable_indicator_iff hKmeas).mpr (integrableOn_const hKfin)
    calc
      ‖∫ x, f x * (O x - O γ) ∂μG‖ ≤ ∫ x, K.indicator (fun _ => ε) x ∂μG := by
        refine norm_integral_le_of_norm_le hgi (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ K
        · have hfx : f x = 1 := by
            change K.indicator (fun _ => (1 : ℂ)) x = 1
            simp [hx]
          rw [hfx, one_mul, Set.indicator_of_mem hx, ← dist_eq_norm]
          exact (hKsub x hx).1.1.le
        · have hfx : f x = 0 := by
            change K.indicator (fun _ => (1 : ℂ)) x = 0
            simp [hx]
          rw [hfx, zero_mul, norm_zero, Set.indicator_of_notMem hx]
      _ = ε * m := by
        rw [integral_indicator_const _ hKmeas, smul_eq_mul, mul_comm]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmpos.le] at hbound
  rw [dist_comm, dist_eq_norm]
  exact le_of_mul_le_mul_right hbound hmpos

end TraceAverage

section GeneralLinear

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- **Elliptic orbital integrals of coefficients of `GL_n` from local analytic input.** Let `π`
be an admissible representation of `GL_n(F)` with formal degree `d` for a Haar measure `μ` on
`GL_n(F) / Z`, and let its character have the value `c` at `γ`. If the orbital functions
`o x : gZ ↦ ℓ(π(g x g⁻¹) v)` are integrable with bounded `L¹` norms for `x` in an open
neighbourhood of `γ`, and their integrals are continuous at `γ`, then
`∫_{G/Z} ℓ(π(g γ g⁻¹) v) dμ(gZ) = d⁻¹ ℓ(v) c`. -/
theorem integral_orbitalCoefficient_eq_of_tendsto_generalLinear :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
      [μ.IsHaarMeasure] {W : Type uV} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F) W) (hπ : IsAdmissible π) (d : ℝ),
      IsCentralFormalDegree μ π d →
      ∀ (γ : GeneralLinear n F) (c : ℂ), HasCharacterValue π hπ γ c →
      ∀ (v : W) (ℓ : SmoothDual π)
        (o : GeneralLinear n F → GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) → ℂ),
        (∀ x g : GeneralLinear n F, o x (QuotientGroup.mk g) = ℓ.val (π (g * x * g⁻¹) v)) →
        ∀ U : Set (GeneralLinear n F), IsOpen U → γ ∈ U → ∀ B : ℝ,
        (∀ x ∈ U, Integrable (o x) μ ∧ ∫ q, ‖o x q‖ ∂μ ≤ B) →
        Tendsto (fun x => ∫ q, o x q ∂μ) (𝓝 γ) (𝓝 (∫ q, o γ q ∂μ)) →
        ∫ q, o γ q ∂μ = (d : ℂ)⁻¹ * ℓ.val v * c := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  intro μ _ W _ _ π hπ d hd γ c hc v ℓ o ho U hU hγU B hB hcont
  let G := GeneralLinear n F
  have : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μG : Measure G := Measure.haar
  have : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μG
  exact integral_orbitalCoefficient_eq_of_tendsto μ μG hπ hd v ℓ (hc μG) o ho hU hγU hB hcont

/-- **Clozel's Proposition 5 (ii) for `GL_n` from the analytic input.** The local `L¹` bound and
the continuity at `γ` of the elliptic orbital integrals of the coefficients
(`EllipticOrbitalCoefficientContinuityStatement`) imply the orbital integral formula
`EllipticOrbitalCoefficientStatement`. -/
theorem ellipticOrbitalCoefficient_of_continuity
    (h : EllipticOrbitalCoefficientContinuityStatement.{u, uV}) :
    EllipticOrbitalCoefficientStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn _ _ μ _ W _ _ π hπ hirr d hd γ hγ c hc v ℓ
  obtain ⟨o, ho, U, hU, hγU, B, hB, hcont⟩ := h F n hn μ π hπ hirr γ hγ v ℓ
  exact ⟨o γ, fun g => ho γ g, (hB γ hγU).1,
    integral_orbitalCoefficient_eq_of_tendsto_generalLinear F n μ π hπ.isAdmissible d hd γ c hc
      v ℓ o ho U hU hγU B hB hcont⟩

end GeneralLinear

end Langlands.BaseChange
