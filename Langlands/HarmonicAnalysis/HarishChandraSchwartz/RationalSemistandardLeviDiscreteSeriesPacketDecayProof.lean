import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPacketDecayReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCartanCentralHeight
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCenterHeightProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCentralFiberAdapter
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralSubgroupSquareIntegrabilityTransfer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardLeviXiEstimates
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.HermitianSchurOrthogonality
import Langlands.Representation.Plancherel.CoefficientTensorPullback
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-! # Decay of a discrete-series wave packet on a semistandard Levi -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact Langlands.GroupScheme
open Langlands.Haar Langlands.Plancherel Langlands.HarmonicAnalysis.TorusFourier
open Langlands.Global.Hecke

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalDecaySecondCountable
  rationalDecayT2 rationalDecayNonarchimedean

private theorem exists_uniform_torusFourier_bound {J : Type*} [Fintype J] [DecidableEq J]
    (lam : Measure (J → Circle)) [IsFiniteMeasure lam] [lam.IsMulLeftInvariant]
    {f : (J → Circle) → ℂ} (hf : IsSmoothFiniteTorusFunction f) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : J → ℤ,
      ‖torusFourierCoeff lam f n‖ ≤ B * (1 + ‖n‖) ^ (-r) := by
  let k := ⌈r⌉₊
  obtain ⟨B₀, hB₀⟩ := exists_norm_le_of_isSmooth hf
  choose B hB using fun j : J =>
    exists_norm_le_of_isSmooth (isSmoothFiniteTorusFunction_iterate_torusPartialDeriv hf j k)
  let M := max B₀ 0 + ∑ j, max (B j) 0
  have hM : 0 ≤ M := add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
  refine ⟨2 ^ k * (1 + Fintype.card J) * (M * lam.real Set.univ), by positivity, fun n => ?_⟩
  apply norm_torusFourierCoeff_le_rpow lam hf (Nat.le_ceil r) (n := n)
  · intro z
    exact (hB₀ z).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)))
  · intro j z
    exact (hB j z).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (le_max_right _ _))))

section Rational

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {ν : cocharacterLattice S} {K : Subgroup (rationalPoints G)}
  (hKo : IsOpen (K : Set (rationalPoints G))) (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  {a : T.toGrp ⟶ G}

open SplitCenterHeight

include hKo in
/-- Coefficient decay on the norm kernel gives full-height decay after multiplication by a
rapidly decreasing weight in the central valuation coordinates. -/
private theorem exists_coefficient_decay_with_central_weight
    (hG : IsConnectedReductive G) (ha : IsSplitComponent a)
    {A : SmoothRep.{0, u, uV} ℂ (rationalPoints G)} (c : CoefficientTensor A)
    (central : UnitaryCentralCharacter A.representation)
    (hrapid : HasRapidlyDecreasingCoefficientsOn (rationalXi hKc hPK) (rationalHeight ρ)
      (rationalCommonNormKernel G) A.representation)
    (frequency : rationalPoints G → ℝ) (hf0 : ∀ g, 0 ≤ frequency g)
    (hfreq : ∀ ψ : rationalCharacters G, ∃ E : ℝ, 0 ≤ E ∧
      ∀ g, |(valuation ψ g : ℝ)| ≤ E * frequency g)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : rationalPoints G,
      ‖coefficientTensorMap A c g‖ * (1 + frequency g) ^ (-r) ≤
        C * rationalXi hKc hPK g * (1 + rationalHeight ρ g) ^ (-r) := by
  classical
  let Z := (rationalPoints.map a).range
  have hCentral : Z ≤ Subgroup.center (rationalPoints G) :=
    ha.isCentralSplitTorus.isCentral.range_le_center
  let : Z.Normal := Z.normal_of_le_center hCentral
  let H := rationalCommonNormKernel G ⊔ Z
  let J := rationalPoints G ⧸ H
  let : Finite J := finite_rationalCentralQuotient a ha.isCentralSplitTorus.isCentral
    (finiteIndex_splitValuationImage_of_isSplitComponent hG a ha)
  let : Fintype J := Fintype.ofFinite J
  let t (j : J) : rationalPoints G := j.out
  let σ : rationalPoints G → ℝ := rationalHeight ρ
  let Ξ : rationalPoints G → ℝ := rationalXi hKc hPK
  obtain ⟨I, _, ψ, B, b, hB, hb, hHeight, _⟩ := exists_splitCenter_comparison hG ha ρ
  choose E hE hVal using fun k => hfreq (ψ k)
  choose C hC using fun j : J => isRapidlyDecreasingOn_coefficientTensorMap hrapid
    (coefficientTensorAction A (t j, 1) c) r
  choose D hD using fun j : J => rationalXi_uniformTranslationBound hKo hKc hPK 1 (t j)⁻¹
  let L (j : J) : ℝ := 1 + σ (t j) + B +
    b * ((∑ k, |(valuation (ψ k) (t j) : ℝ)|) + ∑ k, E k)
  have hEtotal : 0 ≤ ∑ k, E k := Finset.sum_nonneg fun k _ => hE k
  have hL (j : J) : 0 < L j := by
    have ht := rationalHeight_nonneg ρ (t j)
    have hsum : 0 ≤ ∑ k, |(valuation (ψ k) (t j) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold L
    dsimp only [σ] at ⊢
    positivity
  let M (j : J) : ℝ := max (C j) 0 * max (D j) 0 * (L j) ^ r
  have hM (j : J) : 0 ≤ M j :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg (hL j).le _)
  refine ⟨∑ j, M j, Finset.sum_nonneg fun j _ => hM j, fun g => ?_⟩
  let j : J := QuotientGroup.mk g
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  have ht : t j = g * h := hh
  obtain ⟨n₀, hn₀, z, hz, hdecomp⟩ := Subgroup.mem_sup_of_normal_right.mp (H.inv_mem h.property)
  let n := t j * n₀ * (t j)⁻¹
  have hn : n ∈ rationalCommonNormKernel G := Subgroup.Normal.conj_mem inferInstance n₀ hn₀ (t j)
  have hg : g = n * t j * z := by
    have hg' : g = t j * (h : rationalPoints G)⁻¹ := by rw [ht]; group
    rw [hg', ← hdecomp]
    dsimp [n]
    group
  have hXi : Ξ (n * t j) = Ξ g := by
    rw [hg, Subgroup.mem_center_iff.mp (hCentral hz) (n * t j)]
    exact (rationalXi_mul_of_mem_range hKo hKc hPK ha.isCentralSplitTorus.isCentral hz _).symm
  have hXiN : Ξ n ≤ max (D j) 0 * Ξ g := by
    have hd := hD j (n * t j)
    simp only [one_mul, mul_inv_cancel_right] at hd
    exact (show Ξ n ≤ D j * Ξ (n * t j) from hd).trans (by
      rw [hXi]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rationalXi_nonneg hKc hPK g))
  have hnorm : ‖coefficientTensorMap A c g‖ =
      ‖coefficientTensorMap A (coefficientTensorAction A (t j, 1) c) n‖ := by
    let χ : Z →* ℂˣ := central.character.comp (Subgroup.inclusion hCentral)
    have hχ (w : Z) (v : A) : A.representation w v = (χ w : ℂ) • v :=
      central.acts ⟨w, hCentral w.property⟩ v
    have hχnorm : ‖(χ ⟨z, hz⟩ : ℂ)‖ = 1 := central.norm_eq_one ⟨z, hCentral hz⟩
    rw [hg, coefficientTensorMap_mul_of_central Z hχ c (n * t j) ⟨z, hz⟩, norm_mul,
      hχnorm, one_mul, coefficientTensorMap_action]
    simp only [inv_one, one_mul]
  have hsum : (∑ k, |(valuation (ψ k) z : ℝ)|) ≤
      (∑ k, E k) * frequency g + ∑ k, |(valuation (ψ k) (t j) : ℝ)| := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hv : valuation (ψ k) z = valuation (ψ k) g - valuation (ψ k) (t j) := by
      rw [hg, valuation_mul, valuation_mul, valuation_eq_zero_of_mem hn, zero_add]
      abel
    rw [hv, Int.cast_sub, sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_left (hVal k g) _)
  have hZ : σ z ≤ B + b * ((∑ k, E k) * frequency g +
      ∑ k, |(valuation (ψ k) (t j) : ℝ)|) :=
    (hHeight z hz).trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum hb) _)
  have hGheight : σ g ≤ σ n + σ (t j) + σ z := by
    rw [hg]
    exact (rationalHeight_mul_le ρ _ _).trans (add_le_add_left (rationalHeight_mul_le ρ _ _) _)
  have hL₁ : 0 ≤ L j - 1 := by
    dsimp only [L]
    have hsum : 0 ≤ (∑ k, |(valuation (ψ k) (t j) : ℝ)|) + ∑ k, E k :=
      add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hEtotal
    linarith [rationalHeight_nonneg ρ (t j), mul_nonneg hb hsum]
  have hx : 1 ≤ 1 + σ n := le_add_of_nonneg_right (rationalHeight_nonneg ρ n)
  have hy : 1 ≤ 1 + frequency g := le_add_of_nonneg_right (hf0 g)
  have hhgt : 1 + σ g ≤ L j * ((1 + σ n) * (1 + frequency g)) := by
    calc 1 + σ g ≤ (1 + σ n) + (L j - 1) * (1 + frequency g) := by
          dsimp only [L]
          have hbase : 0 ≤ σ (t j) + B + b * ∑ k, |(valuation (ψ k) (t j) : ℝ)| :=
            add_nonneg (add_nonneg (rationalHeight_nonneg ρ _) hB)
              (mul_nonneg hb (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          nlinarith only [hGheight, hZ, mul_nonneg hbase (hf0 g), mul_nonneg hb hEtotal]
      _ ≤ (1 + σ n) * (1 + frequency g) +
          (L j - 1) * ((1 + σ n) * (1 + frequency g)) :=
        add_le_add (le_mul_of_one_le_right (zero_le_one.trans hx) hy)
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans hy) hx) hL₁)
      _ = L j * ((1 + σ n) * (1 + frequency g)) := by ring
  have hpow : (1 + σ n) ^ (-r) * (1 + frequency g) ^ (-r) ≤
      (L j) ^ r * (1 + σ g) ^ (-r) := by
    rw [← Real.mul_rpow (zero_le_one.trans hx) (zero_le_one.trans hy)]
    exact rpow_neg_le_of_le_mul (by have := rationalHeight_nonneg ρ g; positivity) (hL j) hr hhgt
  have hXi0 := rationalXi_nonneg hKc hPK g
  have hXiN0 := rationalXi_nonneg hKc hPK n
  have hfweight0 := Real.rpow_nonneg (zero_le_one.trans hy) (-r)
  have hnweight0 := Real.rpow_nonneg (zero_le_one.trans hx) (-r)
  have hdec0 : 0 ≤ (1 + σ g) ^ (-r) := by have := rationalHeight_nonneg ρ g; positivity
  have hbound := hC j n hn
  change ‖coefficientTensorMap A (coefficientTensorAction A (t j, 1) c) n‖ ≤
    C j * Ξ n * (1 + σ n) ^ (-r) at hbound
  rw [hnorm]
  calc _ ≤ (max (C j) 0 * Ξ n * (1 + σ n) ^ (-r)) * (1 + frequency g) ^ (-r) := by
        refine mul_le_mul_of_nonneg_right (hbound.trans ?_) hfweight0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXiN0)
          hnweight0
    _ ≤ max (C j) 0 * (max (D j) 0 * Ξ g) * ((L j) ^ r * (1 + σ g) ^ (-r)) := by
        rw [mul_assoc (max (C j) 0 * Ξ n)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hXiN (le_max_right _ _)) hpow
          (mul_nonneg hnweight0 hfweight0)
          (mul_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) hXi0))
    _ = M j * Ξ g * (1 + σ g) ^ (-r) := by dsimp only [M]; ring
    _ ≤ (∑ j, M j) * Ξ g * (1 + σ g) ^ (-r) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ j)) hXi0) hdec0

end Rational

namespace RationalSemistandard.WavePacketPairing

attribute [local instance] rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean modelAffine modelTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (mu p).IsHaarMeasure]
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

local instance packetTraceAffine {q : SemistandardSpectralIndex i}
    (s : SemistandardLeviCompactTrace q K ν) : IsAffineHom s.model.scheme.X.hom :=
  s.model.reductive.isAffineHom

local instance packetTraceFiniteType {q : SemistandardSpectralIndex i}
    (s : SemistandardLeviCompactTrace q K ν) : LocallyOfFiniteType s.model.scheme.X.hom := by
  let := s.model.reductive.smooth
  infer_instance

variable (ν K) in
/-- The estimate in VI.3.1 for a packet of a discrete series of the Levi itself. -/
theorem leviDiscreteSeriesWavePacketDecayStatement :
    LeviDiscreteSeriesWavePacketDecayStatement.{u, uV} a ha mu ν K ρ hi := by
  intro hν hρ hSpecial q s π hBorel hsq c lam hfinite hleft φ hφ r
  let : BorelSpace (levi q ⧸ (chosenLeviModel q).splitCenter (a q)) := hBorel
  classical
  let m₀ := chosenLeviModel q
  let m := s.model
  let e := m.pointHomeomorph
  let e₀ := m₀.pointHomeomorph
  let iM := semistandardLeviSplitTorus q m.represents
  have hiM : IsMaximalSplitTorus iM :=
    isMaximalSplitTorus_semistandardLeviSplitTorus q m.represents m.closed hi
  let ρM := ρ.restrict m.inclusion
  -- Transport the discrete series and its coefficient tensor to the model of the compact trace.
  let CM := (m₀.splitCenter (a q)).comap e.toMonoidHom
  let : MeasurableSpace (rationalPoints m.scheme ⧸ CM) := borel _
  let : BorelSpace (rationalPoints m.scheme ⧸ CM) := ⟨rfl⟩
  let πM := IrreducibleAdmissibleRep.pullback e π
  let cM := coefficientTensorPullbackEquiv e π.obj c
  let muCM := centralSubgroupPullbackMeasure e (m₀.splitCenter (a q)) (mu q)
  have hCM := centralSubgroup_comap_le_center e _ (m₀.splitCenter_le_center (a q) (ha q))
  have hsqM : IsSquareIntegrableModCentralSubgroup CM hCM πM.obj.representation muCM :=
    isSquareIntegrableModCentralSubgroup_pullback e _ (mu q) _ π.obj.representation hsq
  let : IsAffine m.scheme.X.left := isAffine_of_isAffineHom m.scheme.X.hom
  obtain ⟨T', b, hb⟩ := exists_isSplitComponent m.scheme
  let : (rationalPoints.map b).range.Normal :=
    Subgroup.normal_of_le_center hb.isCentralSplitTorus.isCentral.range_le_center
  let : MeasurableSpace (rationalPoints m.scheme ⧸ (rationalPoints.map b).range) := borel _
  let : BorelSpace (rationalPoints m.scheme ⧸ (rationalPoints.map b).range) := ⟨rfl⟩
  let muA : Measure (rationalPoints m.scheme ⧸ (rationalPoints.map b).range) := Measure.haar
  let : muA.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure (rationalPoints m.scheme ⧸
    (rationalPoints.map b).range)).IsHaarMeasure
  have hsqA := isSquareIntegrable_splitComponent_of_centralSubgroup m.reductive b hb πM
    CM hCM muCM hsqM muA
  obtain ⟨K₀, hK₀, _, _, hbasis, hcover, _⟩ := hasSpecialPacketCompact hiM ν m.reductive s.generic
  have hrapid := hasRapidlyDecreasingCoefficientsOn_of_squareIntegrable s.compact.isOpen
    s.isCompact s.iwasawa m.reductive hiM s.generic hK₀ hbasis hcover ρM hb muA πM.obj hsqA
  obtain ⟨central, _⟩ := hsqA.2
  -- Use the original torus coordinates, including when the compact uses a different model.
  let freq (x : levi q) := rationalValuationCoordinates m₀.scheme m₀.reductive (e₀.symm x)
  let frequency (g : rationalPoints m.scheme) : ℝ := ‖freq (e g)‖
  have hfreq (ψ : rationalCharacters m.scheme) : ∃ B : ℝ, 0 ≤ B ∧ ∀ g,
      |(SplitCenterHeight.valuation ψ g : ℝ)| ≤ B * frequency g := by
    let f := (m₀.schemeIso m).hom
    obtain ⟨B, hB, hval⟩ := exists_abs_rationalCharacterValuation_le_coordinates
      m₀.reductive (characterRestrict f ψ)
    refine ⟨B, hB, fun g => ?_⟩
    have hg : rationalPoints.map f (e₀.symm (e g)) = g := by
      rw [← m₀.pointChange_eq_map m]
      change e.symm (e₀ (e₀.symm (e g))) = g
      rw [e₀.apply_symm_apply, e.symm_apply_apply]
    have h := rationalCharacterValuation_characterRestrict f ψ (e₀.symm (e g))
    rw [hg] at h
    simpa only [SplitCenterHeight.valuation, ← h, frequency, freq] using hval (e₀.symm (e g))
  let r' := max r 0
  obtain ⟨A, hA, hcoef⟩ := exists_coefficient_decay_with_central_weight s.compact.isOpen
    s.isCompact s.iwasawa ρM m.reductive hb cM central hrapid frequency
    (fun _ => norm_nonneg _) hfreq (le_max_right r 0)
  let coordinates := m₀.unitaryCoordinates
  let lamT := lam.map coordinates
  let : IsFiniteMeasure lamT := lam.isFiniteMeasure_map coordinates
  let : lamT.IsMulLeftInvariant := isMulLeftInvariant_map coordinates.toMonoidHom.toMulHom
    coordinates.continuous.measurable coordinates.surjective
  obtain ⟨B, hB, hFourier⟩ := exists_uniform_torusFourier_bound lamT hφ r'
  have hEval (z : Fin (rationalImageRank m₀.scheme) → Circle) (x : levi q) :
      ((coordinates.symm z).val x : ℂ) = torusCharacter (freq x) z :=
    rationalUnitaryUnramifiedCharacter_apply m₀.scheme m₀.reductive z (e₀.symm x)
  have hInt (x : levi q) :
      (∫ z, φ z * (z.val x : ℂ) ∂lam) = torusFourierCoeff lamT (φ ∘ coordinates.symm) (freq x) := by
    let integrand := fun z => φ (coordinates.symm z) * torusCharacter (freq x) z
    have hcont : Continuous integrand := hφ.continuous.mul (continuous_torusCharacter (freq x))
    have hCoord : Measurable coordinates := coordinates.continuous.measurable
    calc (∫ z, φ z * (z.val x : ℂ) ∂lam) = ∫ z, integrand (coordinates z) ∂lam := by
          apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only [integrand]
          rw [← hEval, coordinates.symm_apply_apply]
      _ = ∫ z, integrand z ∂lamT :=
        (integral_map hCoord.aemeasurable hcont.aestronglyMeasurable).symm
  refine ⟨B * A, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := e.surjective x
  have hHeight := rationalHeight_restrict_semistandardLevi ρ q m g
  have hnonneg : 0 ≤ rationalHeight ρM g := rationalHeight_nonneg ρM g
  have hweight : (1 + rationalHeight ρM g) ^ (-r') ≤ (1 + rationalHeight ρM g) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hnonneg) (neg_le_neg (le_max_left r 0))
  rw [integral_mul_const, hInt, norm_mul, ← coefficientTensorMap_coefficientTensorPullbackEquiv e π.obj c g,
    s.model.literalXi_pointHomeomorph s.isCompact s.iwasawa g, ← hHeight]
  calc _ ≤ (B * (1 + frequency g) ^ (-r')) * ‖coefficientTensorMap πM.obj cM g‖ :=
      mul_le_mul_of_nonneg_right (hFourier (freq (e g))) (norm_nonneg _)
    _ = B * (‖coefficientTensorMap πM.obj cM g‖ * (1 + frequency g) ^ (-r')) := by ring
    _ ≤ B * (A * rationalXi s.isCompact s.iwasawa g * (1 + rationalHeight ρM g) ^ (-r')) :=
      mul_le_mul_of_nonneg_left (hcoef g) hB
    _ = (B * A) * rationalXi s.isCompact s.iwasawa g * (1 + rationalHeight ρM g) ^ (-r') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight
      (mul_nonneg (mul_nonneg hB hA) (rationalXi_nonneg s.isCompact s.iwasawa g))

open WeylDescent InvariantComparison

variable {hG : IsConnectedReductive G}
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
    OrbitPacketData (C.presentation t.1) (base a ha mu t))
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)

/-- The pointwise weighted expansion suffices for rapid decay on the common Levi. -/
theorem commonLeviWeakPacketDecayStatement_of_expansion
    (hExpansion : CommonLeviWeakTermExpansionStatement C hindex Q hK hPK ρ hi) :
    CommonLeviWeakPacketDecayStatement C hindex Q hK hPK ρ hi :=
  commonLeviWeakPacketDecayStatement_of_inputs C hindex Q hK hPK ρ hi hExpansion
    (leviDiscreteSeriesWavePacketDecayStatement a ha mu ν K ρ hi)

end RationalSemistandard.WavePacketPairing

end Langlands.HarishChandraSchwartz
