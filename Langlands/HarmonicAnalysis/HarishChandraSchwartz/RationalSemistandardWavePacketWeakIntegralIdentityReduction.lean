import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularization

/-! # The weak-term integral from its regularization

Waldspurger's evaluation of `X^w = ∫_{U'} e'(u) du` in the proof of VI.4.1(ii) passes through
the regularized integrals `X^w(ε) = ∫_{U'} δ_{P̄'}(m_{P̄'}(u))^ε e'(u) du`. This module proves
`CommonLeviWeakIntegralIdentityStatement` from the two analytic inputs stated in
`RationalSemistandardWavePacketWeakRegularization`: the integrability of the regularized
integrand on `U' × O` and the bounded almost-everywhere limit of its inner integrals. The
argument is dominated convergence on `U'`, Fubini's theorem and dominated convergence on the
orbit `O`.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
    OrbitPacketData (C.presentation t.1) (base a ha mu t))

variable {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **The weak-term integral as the Weyl sum, from its regularization** (Waldspurger VI.4.1,
proof of (ii), the passage from `X^w(ε)` to `X^w`). The integrability of the regularized
integrand on `U' × O` and the bounded almost-everywhere limit of its inner integrals imply
`CommonLeviWeakIntegralIdentityStatement`. -/
theorem commonLeviWeakIntegralIdentity_of_regularized
    (hint : CommonLeviRegularizedWeakIntegrabilityStatement C hindex Q hK hPK ρ hi)
    (hlim : CommonLeviRegularizedWeakLimitStatement C hindex Q hK hPK ρ hi) :
    CommonLeviWeakIntegralIdentityStatement C hindex Q hK hPK ρ hi := by
  intro hnu hρ hspecial hsource hleviHaar hmem τ hτ t q hlevi hnorm W lift hlift v m he
  have : LocallyCompactSpace (radical q) := (isClosed_radical q).locallyCompactSpace
  have : SecondCountableTopology F := localField_secondCountableTopology F
  have : SecondCountableTopology (radical q) :=
    TopologicalSpace.Subtype.secondCountableTopology (radical q : Set (rationalPoints G))
  have : SFinite (subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q)) :=
    inferInstance
  set μU := subgroupCompactOpenHaar K hK (radical q) (isClosed_radical q) with hμU
  set μO := GlobalSynthesis.componentOrbitMeasure a ha mu hindex t with hμO
  let _ := hG.finite_relativeWeylGroup i hi
  have hFactor : OppositeIwasawaFactorization (C.presentation q) K :=
    oppositeIwasawaFactorization_of_compactData (C.presentation q) K (d _) (hsource.2.1 _)
  set h : rationalPoints G → ℝ := oppositeIwasawaModulus (C.presentation q) K hFactor with hh
  have hpos : ∀ g, 0 < h g := oppositeIwasawaModulus_pos (C.presentation q) K hFactor
  set e : radical q → ℂ := commonLeviWeakIntegrand C hindex Q τ t q v m with he_def
  set f : ℝ → radical q × GlobalForm.OrbitPoint a ha mu t → ℂ :=
    fun ε => commonLeviRegularizedWeakIntegrand C Q τ t q hFactor ε v m with hf_def
  have hf : ∀ ε, 0 < ε → Integrable (f ε) (μU.prod μO) := fun ε hε =>
    hint hnu hρ hspecial hsource hleviHaar hmem τ hτ t q hlevi hFactor v m ε hε
  have hinner : ∀ ε (x : radical q),
      ∫ ω, f ε (x, ω) ∂μO = ((h (x : rationalPoints G) ^ ε : ℝ) : ℂ) * e x := by
    intro ε x
    simp only [hf_def, he_def, commonLeviRegularizedWeakIntegrand, commonLeviWeakIntegrand,
      commonLeviWeakTerm]
    exact integral_const_mul _ _
  obtain ⟨ε₀, hε₀, B, hB, hY⟩ :=
    hlim hnu hρ hspecial hsource hleviHaar hmem τ hτ t q hlevi hnorm lift hlift hFactor v m
  -- Fubini: the regularized `U'`-integral is the orbit integral of the inner integrals.
  have hswap : ∀ ε, 0 < ε → ∫ x, ((h (x : rationalPoints G) ^ ε : ℝ) : ℂ) * e x ∂μU =
      ∫ ω, commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω ∂μO := by
    intro ε hε
    have hs := integral_integral_swap (f := fun x ω => f ε (x, ω)) (hf ε hε)
    simp only [hinner] at hs
    exact hs
  -- Dominated convergence on `U'`, dominated by `‖e‖ + ∫_O ‖f 1‖`.
  have hlim1 : Tendsto (fun ε : ℝ => ∫ x, ((h (x : rationalPoints G) ^ ε : ℝ) : ℂ) * e x ∂μU)
      (𝓝[>] 0) (𝓝 (∫ x, e x ∂μU)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖e x‖ + ∫ ω, ‖f 1 (x, ω)‖ ∂μO) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hm := (hf ε hε).integral_prod_left.aestronglyMeasurable
      simpa only [hinner] using hm
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      refine Eventually.of_forall fun x => ?_
      have hx := hpos (x : rationalPoints G)
      have h1 : h (x : rationalPoints G) ^ ε ≤ 1 + h (x : rationalPoints G) := by
        rcases le_total (h (x : rationalPoints G)) 1 with hle | hge
        · linarith [Real.rpow_le_one hx.le hle hε.1.le]
        · have h3 := Real.rpow_le_rpow_of_exponent_le hge hε.2.le
          rw [Real.rpow_one] at h3
          linarith
      have h2 : h (x : rationalPoints G) * ‖e x‖ ≤ ∫ ω, ‖f 1 (x, ω)‖ ∂μO := by
        have h3 : ‖∫ ω, f 1 (x, ω) ∂μO‖ ≤ ∫ ω, ‖f 1 (x, ω)‖ ∂μO :=
          norm_integral_le_integral_norm _
        rw [hinner, norm_mul, Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg hx.le] at h3
        exact h3
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
      have h4 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (e x))
      linarith
    · exact he.norm.add (hf 1 one_pos).integral_norm_prod_left
    · refine Eventually.of_forall fun x => ?_
      have hc : Tendsto (fun ε : ℝ => h (x : rationalPoints G) ^ ε) (𝓝[>] 0) (𝓝 1) := by
        have h3 := (Real.continuousAt_const_rpow (a := h (x : rationalPoints G)) (b := 0)
          (hpos _).ne').tendsto
        rw [Real.rpow_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have h3 := ((Complex.continuous_ofReal.tendsto 1).comp hc).mul_const (e x)
      simpa using h3
  -- Dominated convergence on the orbit, dominated by the constant `B`.
  have hlim2 : Tendsto
      (fun ε : ℝ => ∫ ω, commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω ∂μO)
      (𝓝[>] 0)
      (𝓝 (∫ ω, sourceWeylScale hG C.presentation hK t.1 •
        semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
          (fun w => constantTermWeylOrbit C (lift w) v ω 1 m) ∂μO)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ hY
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hf ε hε).integral_prod_right.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact hB ε hε
    · exact integrable_const B
  have hlim2' : Tendsto
      (fun ε : ℝ => ∫ x, ((h (x : rationalPoints G) ^ ε : ℝ) : ℂ) * e x ∂μU) (𝓝[>] 0)
      (𝓝 (∫ ω, sourceWeylScale hG C.presentation hK t.1 •
        semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
          (fun w => constantTermWeylOrbit C (lift w) v ω 1 m) ∂μO)) := by
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (hswap ε hε).symm
  rw [tendsto_nhds_unique hlim1 hlim2', integral_smul]

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
