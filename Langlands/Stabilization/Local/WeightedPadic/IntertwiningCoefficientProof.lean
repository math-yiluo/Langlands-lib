import Langlands.Stabilization.Local.WeightedPadic.IntertwiningCoefficient
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningHeightFiberProof
import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwiningProof

/-! # Recovering Laurent coefficients from compact height fibers -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Topology MeasureTheory Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted TwistPolynomial
open Plancherel Plancherel.ActualCommonLeviV3 Plancherel.ActualCommonLeviTensor
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviPresentationComparison
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup centralizerClosedImmersion centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
open QuotientIntegration

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
universe u v r t

namespace StandardChart
open private expansion_operator from Langlands.Stabilization.Local.WeightedPadic.StandardIntertwiningProof
open private countable convolution fiber_sum test test_identity from
  Langlands.Stabilization.Local.WeightedPadic.IntertwiningFourier

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L Q : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
  {A : IntertwinerFraction Λ H H'}

private theorem on_translates (hj : Function.Injective j) (ha : A.Continues L Q e τ m i j)
    (U : Set (ComplexTwist Λ)) (ho : IsOpen U) (a : ComplexTwist Λ)
    (hu : ∀ b, a * unitary b ∈ U) (B : ComplexTwist Λ → H →L[ℂ] H')
    (d : ComplexTwist Λ → ℂ) (hd : FiniteExpansion d) (hb : ∀ v, FiniteExpansion (fun z => B z v))
    (hn : ∀ z ∈ U, d z ≠ 0)
    (ht : ∀ z ∈ U, ∃ T, StandardIntegral L Q e τ m i j z T ∧ B z = d z • T) :
    ∃ z₀, ∀ s, let z := z₀ * unitary s
               ∃ T, StandardIntegral L Q e τ m i j z T ∧
                 laurent A.num (twistValues z) = laurent A.den (twistValues z) • T := by
  have hr : U ⊆ region m i j := by
    apply interior_maximal _ ho
    intro z hz
    obtain ⟨T,hT,_⟩ := ht z hz
    exact ⟨T,hT⟩
  obtain ⟨x,hx,hax⟩ := (dense (den_ne ha)).inter_open_nonempty U ho ⟨_,hu 0⟩
  have he : ∀ z : ComplexTwist Λ, d z • laurent A.num (twistValues z) =
      laurent A.den (twistValues z) • B z := by
    apply (hd.smul (FiniteExpansion.of_laurent A.num)).eq_of_eventually
      ((FiniteExpansion.of_laurent A.den).smul (expansion_operator B hb)) x
    filter_upwards [ho.mem_nhds hx, (open_den A).mem_nhds hax] with z hz hAz
    obtain ⟨T,hT,hB⟩ := ht z hz
    rw [value_eq (A := A) hAz, unique hj (ha.2 z (hr hz) hAz) hT, hB, smul_comm]
  refine ⟨a,fun s => ?_⟩
  obtain ⟨T,hT,hB⟩ := ht _ (hu s)
  refine ⟨T,hT,smul_right_injective _ (hn _ (hu s)) ?_⟩
  dsimp only
  rw [he, hB, smul_comm]

private theorem translated_integrals [CharZero F] {N : OpenSubgroup (rationalPoints X.G)}
    (hL : CommonLevi L Q) (hN : N.toSubgroup ≤ L.L.chart.K)
    (hi : FixedBlock L e τ N i) (hj : FixedBlock Q e τ N j) (hA : A.Continues L Q e τ m i j) :
    ∃ z₀, ∀ s, let z := z₀ * unitary s
               ∃ T, StandardIntegral L Q e τ m i j z T ∧
                 laurent A.num (twistValues z) = laurent A.den (twistValues z) • T := by
  obtain ⟨χ,s⟩ := exists_presentation L
  obtain ⟨ψ,t⟩ := exists_presentation Q
  have hc := common_centralizer hL s t
  let t' : Realizes χ ψ Q.L.incl Q.L.levi Q.L.radical := ⟨t.parabolic,t.levi.trans hc,t.radical⟩
  obtain ⟨K,hK,hl⟩ := enlarge L
  have hq : Q.L.chart.K ≤ K.toSubgroup := hL.2.2 ▸ hl
  have fl := flat_of_le L hK hl (N := N) (show N.toSubgroup ≤ K.toSubgroup from hN.trans hl)
  have fq := flat_of_le Q hK hq (N := N) (show N.toSubgroup ≤ K.toSubgroup from hN.trans hl)
  have hχK := iwasawa s hl
  have hψK := iwasawa t hq
  obtain ⟨φ,a,Ω,hφ,ha,hΩ⟩ := commonStart.{v,u} L Q e s t hc K hK hχK hψK hL
  let E₀ := leviEquiv s
  have h₁ := leviEquiv_val s
  have h₂ : ∀ x, (E₀ x).val = Q.L.chart.i x := fun x => (h₁ x).trans (common_inclusion hL x)
  let π := inducing τ E₀
  obtain ⟨had,hf,hu⟩ := inducing_good τ E₀
  obtain ⟨p,hp⟩ := hΩ π had hf hu
  obtain ⟨B,hb,_,ht⟩ := restrict_block L Q e τ s t' hc E₀ h₁ h₂ φ hφ.2 K hK hχK hψK
    hl hq p m fl fq i j hi hj
  have hmon := parameter_monomial e E₀ φ hφ.2
  refine on_translates hj.1 hA (φ ⁻¹' p.region) (p.isOpen_region.preimage hφ.1) a
    (fun b => show φ (a * unitary b) ∈ p.region from hp.symm ▸ ha b) B
    (fun z => p.presentation.denominator.val (φ z))
    (regular_pullback φ hmon p.presentation.denominator) hb
    (fun z hz => p.presentation.denominator_nonzero ⟨φ z,hz⟩) ht

omit [FiniteDimensional ℂ H] in
private theorem smooth_coeff (hΛ : FullLattice Λ) (z₀ : ComplexTwist Λ)
    (h : ∀ s, let z := z₀ * unitary s
              ∃ T, StandardIntegral L Q e τ m i j z T ∧
                laurent A.num (twistValues z) = laurent A.den (twistValues z) • T)
    (v : H) (k : Q.L.chart.K) (ℓ : SmoothDual τ.π.representation) (x : Λ) :
    ℓ.val ((j (A.num x v)).val k.val) = ∑ y ∈ A.den.support, A.den y *
      ∫ a in {a | qHeight L e Q k.val a = x - y}, ℓ.val (qSection L e τ Q (i v) k.val a) ∂m.ν := by
  let := countable hΛ
  let R := test j v k ℓ
  let f := fun a => ℓ.val (qSection L e τ Q (i v) k.val a)
  let c := fun x => ∫ a in {a | qHeight L e Q k.val a = x}, f a ∂m.ν
  let b := fun x => ∑ y ∈ A.den.support, A.den y * c (x-y)
  apply sub_eq_zero.mp
  refine series_zero hΛ z₀ (fun x => R (A.num x) - b x) ?_ x
  intro s
  let z := z₀ * unitary s
  obtain ⟨T,hT,he⟩ := h s
  have hv := test_identity hT v k ℓ
  have hp : HasSum (fun x => twistValues z x * R (A.num x)) (R (laurent A.num (twistValues z))) := by
    simp only [laurent, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    apply hasSum_sum_of_ne_finset_zero
    intro y hy
    simp [Finsupp.notMem_support_iff.mp hy]
  have hh := hp.sub (convolution A.den (fiber_sum (qHeight L e Q k.val)
    (fun y => ((qHeight_lc L Q e k.val).isOpen_fiber y).measurableSet) f z hv.1))
  change laurent A.num (twistValues z) = laurent A.den (twistValues z) • T at he
  have hev : (∫ a, twistValues z (qHeight L e Q k.val a) * f a ∂m.ν) = R T := hv.2
  rw [he, map_smul, smul_eq_mul, hev, sub_self] at hh
  exact hh.congr_fun fun y => mul_sub _ _ _

open HarmonicAnalysis

private theorem fiber_vector {D V : Type*} [MeasurableSpace D] [TopologicalSpace D]
    [OpensMeasurableSpace D] [AddCommGroup V] [Module ℂ V]
    (ρ : Measure D) [IsFiniteMeasureOnCompacts ρ] {f : D → V} (hf : IsLocallyConstant f)
    {S : Set D} (hs : IsClopen S) (hc : IsCompact S) :
    ∃ t : V, ∀ l : Module.Dual ℂ V, l t = ∫ a in S, l (f a) ∂ρ := by
  have hi : IsLocallyConstant (S.indicator f) :=
    (LocallyConstant.indicator ⟨f,hf⟩ hs).isLocallyConstant
  have hk : HasCompactSupport (S.indicator f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal Set.support_indicator_subset hs.isClosed)
  let g := compactlySupportedSimpleFunc _ hi hk
  have hg := compactlySupportedSimpleFunc_finMeasSupp ρ _ hi hk
  refine ⟨AlgebraicIntegral.integral ρ g,fun l => ?_⟩
  rw [← AlgebraicIntegral.integral_linearMap g hg l,
    AlgebraicIntegral.integral_eq_bochner _ (hg.map l.map_zero),
    ← integral_indicator hs.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with a
  change l (S.indicator f a) = S.indicator (fun a => l (f a)) a
  by_cases ha : a ∈ S <;> simp [ha]

theorem qSection_lc (f : sections L e τ 0) (k : rationalPoints X.G) :
    IsLocallyConstant (qSection L e τ Q f k) := by
  intro S
  apply (leftQuotient_isOpenQuotientMap (L.L.chart.U.subgroupOf Q.L.chart.U)).isQuotientMap
    |>.isCoinducing.isOpen_preimage.mp
  exact (f.property.1 S).preimage (show Continuous (fun u : Q.L.chart.U => u.val * k) from
    continuous_subtype_val.mul continuous_const)

end StandardChart

open StandardChart

theorem intertwiningCoefficient : IntertwiningCoefficientStatement.{u,v,r,t} := by
  intro F _ _ _ _ _ X M L Q E _ _ Λ e τ H _ _ _ H' _ _ _ m i j A N hL hΛ hN hi hj hA v k ℓ x
  obtain ⟨z₀,h⟩ := translated_integrals hL hN hi hj hA
  have := m.compat.regular
  choose t ht using fun y => fiber_vector m.ν (qSection_lc (Q := Q) (i v) k.val)
    ((qHeight_lc L Q e k.val).isClopen_fiber y) (intertwiningHeightFiber L Q e hL k y)
  have he : (j (A.num x v)).val k.val = ∑ y ∈ A.den.support, A.den y • t (x - y) := by
    apply smoothBidual_injective_of_compact_cofinal (cofinal M) τ.π.representation τ.π.isSmooth
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    change l.val _ = l.val _
    rw [smooth_coeff hΛ z₀ h v k l x]
    simp only [map_sum, map_smul, smul_eq_mul, ht]
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, ht]

end Langlands.Stabilization.Local.WeightedPadic
