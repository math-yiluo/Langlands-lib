import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement
import Langlands.JacquetLanglands.GeneralLinearSupercuspidalCoefficientOrbitalProof
import Langlands.Representation.CompactCentralCoefficientOrbitalProof
import Langlands.JacquetLanglands.DivisionCoefficientMatchingParameters
import Langlands.JacquetLanglands.DivisionCentralizerQuotientMass
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.Analysis.Local.CentralQuotientOrbitalIntegral
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.Representation.CompactCentralFormalDegree
import Langlands.Representation.CentralWindowCoefficientTrace

/-! # Matching cutoff coefficients of a supercuspidal Jacquet–Langlands pair, with their traces

The proof of `SupercuspidalCoefficientDivisionMatchingTraceStatement`: the matching argument of
`supercuspidalCoefficientDivisionMatching` with its explicit rescaling, together with the traces
of the two cut-off coefficients, computed by `distribution_window_coefficient`. See the paired
Markdown. -/

noncomputable section

set_option maxHeartbeats 1300000
set_option maxRecDepth 1600
set_option Elab.async false

namespace Langlands.JacquetLanglands

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis _root_.Topology
open Langlands.BaseChange Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.Induction (quotientInversion compactSpace_leftQuotient_iff)
open BaseChange.PeriodicWindow BaseChange.SupercuspidalCutoff
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] Classical.propDecidable

private theorem orbitalIntegral_zero_of_conjugates {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (g : H)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) g))) (f : H → ℂ)
    (hf : ∀ t : H, f (t⁻¹ * g * t) = 0) : orbitalIntegral g ν f = 0 := by
  have hzero : twistedOrbitFunction (MonoidHom.id H) g f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h t => exact hf t
  simp only [orbitalIntegral, twistedOrbitalIntegral, hzero, Pi.zero_apply, integral_zero]

private theorem map_scalarHaar_subgroupOf {K H : Type*} [Group K] [Group H]
    [TopologicalSpace K] [TopologicalSpace H] [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace H] [BorelSpace H] {Z C : Subgroup H} (h : Z ≤ C)
    (e : K ≃ₜ* Z.subgroupOf C) (s : K ≃ₜ* Z)
    (he : ∀ k, ((e k).val : H) = (s k : H)) (η : Measure K) :
    Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv h) (Measure.map e η) =
      Measure.map s η := by
  let i := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv h
  have hi : Measurable (⇑i) := i.continuous.measurable
  have he' : Measurable (⇑e) := e.continuous.measurable
  change Measure.map i (Measure.map e η) = _
  rw [Measure.map_map hi he']
  congr 1
  funext k
  exact Subtype.ext (he k)

section Cutoff

universe u uV uW

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [IsTopologicalRing D] {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

set_option hygiene false in
local notation "G" => GeneralLinear n F

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

omit [CharZero F] in
private theorem mem_window_detOrd_conj (g t : G) :
    t⁻¹ * g * t ∈ window detOrd n 0 ↔ g ∈ window detOrd n 0 := by
  have he : detOrd (t⁻¹ * g * t) = detOrd g := by
    rw [detOrd_mul, detOrd_mul, detOrd_inv]
    omega
  rw [mem_window, mem_window, he]

omit [CharZero F] [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D]
    [IsModuleTopology F D] [IsTopologicalRing D] in
private theorem mem_window_divisionOrd_conj (x t : Dˣ) :
    t⁻¹ * x * t ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0 ↔
      x ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0 := by
  have he : DivisionCutoff.ord F D (t⁻¹ * x * t) = DivisionCutoff.ord F D x := by
    simp only [DivisionCutoff.ord, map_mul, map_inv]
    congr 1
    rw [mul_comm ((divisionNormOrder F D) t)⁻¹ ((divisionNormOrder F D) x),
      mul_assoc, inv_mul_cancel, mul_one]
  rw [mem_window, mem_window, he]

variable (π : Representation ℂ G V) (τ : Representation ℂ Dˣ W)
  (hπ : GeneralLinear.IsSupercuspidal π) (hn : 0 < n) (hτ : IsSmooth τ)
  (v : V) (ℓ : SmoothDual π) (w : W) (k : SmoothDual τ)

omit [CharZero F] in
private theorem split_cutoff_conj (g t : G) :
    cutoff π ℓ.val hn hπ ℓ.2 v (t⁻¹ * g * t) =
      if g ∈ window detOrd n 0 then ℓ.val (π (t⁻¹ * g * t)⁻¹ v) else 0 := by
  classical
  change (window detOrd n 0).indicator (coeff π ℓ.val v) (t⁻¹ * g * t) = _
  rw [Set.indicator_apply, mem_window_detOrd_conj]
  rfl

omit [CharZero F] [Algebra.IsCentral F D] in
private theorem division_cutoff_conj (x t : Dˣ) :
    DivisionCutoff.cutoff F D τ hτ w k (t⁻¹ * x * t) =
      if x ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0 then
        k.val (τ (t⁻¹ * x * t)⁻¹ w) else 0 := by
  classical
  rw [DivisionCutoff.cutoff_apply, Set.indicator_apply, mem_window_divisionOrd_conj (F := F)]


omit [CharZero F] in
private theorem detOrd_eq_toAdd (g : G) :
    detOrd g = (determinantOrder F n g).toAdd := by
  change detOrd g = (Plancherel.fieldOrderUnits F (GeneralLinear.determinant g)).toAdd
  exact (Plancherel.fieldOrderUnits_toAdd F _).symm

omit [CharZero F] in
/-- A scalar `a` shifts the determinant order by `n ord(a)`. -/
private theorem detOrd_scalar_mul (a : Fˣ) (g : G) :
    detOrd (GeneralLinear.scalar (n := n) a * g) =
      (n : ℤ) * (Plancherel.fieldOrderUnits F a).toAdd + detOrd g := by
  rw [detOrd_eq_toAdd, detOrd_eq_toAdd]
  exact determinantOrder_scalar_mul F n a g

omit [CharZero F] in
private theorem measurableSet_window_detOrd [MeasurableSpace G] [BorelSpace G] :
    MeasurableSet (window detOrd n 0 : Set G) := by
  have he : (window detOrd n 0 : Set G) =
      (fun g => (determinantOrder F n g).toAdd) ⁻¹' {k : ℤ | 0 ≤ k ∧ k < 0 + (n : ℤ)} := by
    ext g
    simp only [mem_window, Set.mem_preimage, Set.mem_ofPred_eq, detOrd_eq_toAdd]
  rw [he]
  exact ((isOpen_discrete _).preimage (continuous_determinantOrder_toAdd F n)).measurableSet

omit [CharZero F] [Algebra.IsCentral F D] [IsTopologicalRing D] in
private theorem measurableSet_window_ord [MeasurableSpace Dˣ] [BorelSpace Dˣ] :
    MeasurableSet (window (DivisionCutoff.ord F D) (Module.finrank F D) 0 : Set Dˣ) :=
  ((isOpen_discrete {k : ℤ | 0 ≤ k ∧ k < 0 + (Module.finrank F D : ℤ)}).preimage
    (DivisionCutoff.isLocallyConstant_ord F D).continuous).measurableSet

end Cutoff

/-- The matching argument of `supercuspidalCoefficientDivisionMatching`, with the rescaling
`a = M⁻¹ N d⁻¹ (-1)^(n-1)`, where `d` is the formal degree of `π` and `N / M` that of `τ` on the
central quotients. On the cut-off coefficients of `(v, ℓ)` and `(w, k)`, both characters are
computed by the Weil formula along the centre and Schur orthogonality: with
`κ = η(𝒪_F^×)` the mass of the units for the common measure `η` on the scalar centers,
`tr π(f) = κ d⁻¹ ℓ(v)` and `tr τ(f') = a κ (M / N) k(w) = (-1)^(n-1) κ d⁻¹ k(w)`. -/
theorem supercuspidalCoefficientDivisionMatchingTrace :
    SupercuspidalCoefficientDivisionMatchingTraceStatement := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn G μ _ ν _ V _ _ W _ _ π τ hPair hsq hsc
  classical
  let : IsTopologicalRing D := Langlands.JacquetLanglands.isTopologicalRing F D
  let : T2Space G := LocalFieldTopology.generalLinear_t2Space F n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel Dˣ
  let : BorelSpace Dˣ := ⟨rfl⟩
  let : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let : TotallyDisconnectedSpace G := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let : SecondCountableTopology G := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : T2Space Dˣ := units_t2Space F D
  let : LocallyCompactSpace Dˣ := units_locallyCompactSpace F D
  let : TotallyDisconnectedSpace Dˣ := units_totallyDisconnectedSpace F D
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : SecondCountableTopology D :=
    (coordinateHomeomorph F D (Module.finBasis F D)).secondCountableTopology
  let : SecondCountableTopology Dˣ :=
    (finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := D)).isEmbedding.secondCountableTopology
  let : LocallyCompactSpace Fˣ := units_locallyCompactSpace F F
  let : MeasurableSpace Fˣ := borel Fˣ
  let : BorelSpace Fˣ := ⟨rfl⟩
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  let : ν.IsMulRightInvariant := divisionUnits_haar_rightInvariant F D ν
  let ZG := Subgroup.center G
  let ZD := Subgroup.center Dˣ
  let : IsClosed (ZG : Set G) := by
    change IsClosed (Subgroup.center G : Set G)
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : IsClosed (ZD : Set Dˣ) := by
    change IsClosed (Subgroup.center Dˣ : Set Dˣ)
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace ZG := (show IsClosed (ZG : Set G) from inferInstance).locallyCompactSpace
  let : LocallyCompactSpace ZD := (show IsClosed (ZD : Set Dˣ) from inferInstance).locallyCompactSpace
  let : SecondCountableTopology ZG := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology ZD := IsEmbedding.subtypeVal.secondCountableTopology
  let sG := splitScalarCenter (F := F) hn
  let sD := divisionScalarCenter F D
  let η : Measure Fˣ := Measure.haar
  let : η.IsMulRightInvariant := ⟨fun a => by
    simpa only [mul_comm] using map_mul_left_eq_self η a⟩
  let ηG : Measure ZG := Measure.map sG η
  let ηD : Measure ZD := Measure.map sD η
  let : ηG.IsHaarMeasure := sG.isHaarMeasure_map η
  let : ηD.IsHaarMeasure := sD.isHaarMeasure_map η
  let : ηG.IsMulRightInvariant := isMulRightInvariant_map sG η
  let : ηD.IsMulRightInvariant := isMulRightInvariant_map sD η
  let : ηG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ηG
  let : ηD.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ηD
  obtain ⟨σG, hσG⟩ := compatibleMeasureExists ZG (show IsClosed (ZG : Set G) from inferInstance) μ ηG
  obtain ⟨σD, hσD⟩ := compatibleMeasureExists ZD (show IsClosed (ZD : Set Dˣ) from inferInstance) ν ηD
  let : MeasurableSpace (G ⧸ ZG) := centralQuotientMeasurableSpace F n
  let : BorelSpace (G ⧸ ZG) := centralQuotientBorelSpace F n
  let : MeasurableSpace (Dˣ ⧸ ZD) := borel (Dˣ ⧸ ZD)
  let : BorelSpace (Dˣ ⧸ ZD) := ⟨rfl⟩
  let μQ : Measure (G ⧸ ZG) := Measure.map (quotientInversion ZG) σG
  let νQ : Measure (Dˣ ⧸ ZD) := Measure.map (quotientInversion ZD) σD
  let : μQ.IsHaarMeasure := hσG.isHaarMeasure_map_quotientInversion
  let : νQ.IsHaarMeasure := hσD.isHaarMeasure_map_quotientInversion
  let : CompactSpace (Dˣ ⧸ ZD) := (compactSpace_leftQuotient_iff ZD).1
    (compactSpace_leftQuotient_divisionUnits F D ZD le_rfl)
  let : νQ.IsMulRightInvariant := CompactFactorization.isMulRightInvariant_of_compactSpace νQ
  let : νQ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure νQ
  let : μQ.IsInvInvariant := centralQuotient_isInvInvariant F n μQ
  let : νQ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant νQ
  obtain ⟨d, hd⟩ := exists_isCentralFormalDegree F n μQ π hsq hPair.isIrreducible
  let M := νQ Set.univ
  have hM0 : M ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne νQ)
  have hMt : M ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  let ν₁ : Measure (Dˣ ⧸ ZD) := M⁻¹ • νQ
  let : IsProbabilityMeasure ν₁ := ⟨by
    change (M⁻¹ • νQ) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hM0 hMt]⟩
  let : ν₁.IsMulRightInvariant := inferInstanceAs (M⁻¹ • νQ).IsMulRightInvariant
  have hνQ : νQ = M • ν₁ := by
    change νQ = M • (M⁻¹ • νQ)
    rw [smul_smul, ENNReal.mul_inv_cancel hM0 hMt, one_smul]
  let : FiniteDimensional ℂ W :=
    irreducibleDivisionUnitsFiniteDimensional F D τ hPair.isAdmissible_right.1 hPair.isIrreducible_right
  let : τ.IsIrreducible := hPair.isIrreducible_right
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) τ.asModule
  let N : ℂ := Module.finrank ℂ W
  have hN : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W)).ne'
  have hMr : (M.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hM0 hMt).ne'
  have hd₀ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.1.ne'
  let c : ℂ := (M.toReal : ℂ)⁻¹ * N * (d : ℂ)⁻¹ * (-1) ^ (n - 1)
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (inv_ne_zero hMr) hN) (inv_ne_zero hd₀)) (by simp)
  -- the formal degree `N / M` of `τ` on the compact central quotient
  have hdD : IsCentralFormalDegree νQ τ ((Module.finrank ℂ W : ℝ) / M.toReal) :=
    Langlands.Representation.isCentralFormalDegree_of_compactSpace νQ τ
      hPair.isAdmissible_right.1 hPair.isIrreducible_right
  have : (Measure.map (quotientInversion (Subgroup.center G)) σG).IsInvInvariant :=
    (show μQ.IsInvInvariant from inferInstance)
  have : (Measure.map (quotientInversion (Subgroup.center Dˣ)) σD).IsInvInvariant :=
    (show νQ.IsInvInvariant from inferInstance)
  -- every central coset meets the order windows in a translate of the units of `F`
  let κ : ℝ := η.real {a : Fˣ | (Plancherel.fieldOrderUnits F a).toAdd = 0}
  have hκG : ∀ g : G, ηG.real {z | z.val * g ∈ window detOrd n 0} = κ := by
    intro g
    rw [measureReal_def]
    dsimp only [κ]
    rw [measureReal_def]
    congr 1
    change (Measure.map sG.toHomeomorph.toMeasurableEquiv η) _ = _
    rw [MeasurableEquiv.map_apply]
    have hpre : sG.toHomeomorph.toMeasurableEquiv ⁻¹' {z : ZG | z.val * g ∈ window detOrd n 0} =
        {a | 0 ≤ (n : ℤ) * (Plancherel.fieldOrderUnits F a).toAdd + detOrd g ∧
          (n : ℤ) * (Plancherel.fieldOrderUnits F a).toAdd + detOrd g < n} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change (sG a).val * g ∈ window detOrd n 0 ↔ _
      rw [splitScalarCenter_val, mem_window, detOrd_scalar_mul, zero_add]
    rw [hpre, Langlands.Representation.measure_setOf_window_eq η (Plancherel.fieldOrderUnits F)
      (Plancherel.fieldOrderUnits_surjective F) hn (detOrd g)]
  have hκD : ∀ x : Dˣ, ηD.real
      {z | z.val * x ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0} = κ := by
    intro x
    rw [measureReal_def]
    dsimp only [κ]
    rw [measureReal_def]
    congr 1
    change (Measure.map sD.toHomeomorph.toMeasurableEquiv η) _ = _
    rw [MeasurableEquiv.map_apply]
    have hpre : sD.toHomeomorph.toMeasurableEquiv ⁻¹'
        {z : ZD | z.val * x ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0} =
        {a | 0 ≤ (Module.finrank F D : ℤ) * (Plancherel.fieldOrderUnits F a).toAdd +
            DivisionCutoff.ord F D x ∧
          (Module.finrank F D : ℤ) * (Plancherel.fieldOrderUnits F a).toAdd +
            DivisionCutoff.ord F D x < Module.finrank F D} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change (sD a).val * x ∈ window (DivisionCutoff.ord F D) (Module.finrank F D) 0 ↔ _
      rw [divisionScalarCenter_val, mem_window, DivisionCutoff.ord_mul,
        DivisionCutoff.ord_scalar, zero_add]
    rw [hpre, Langlands.Representation.measure_setOf_window_eq η (Plancherel.fieldOrderUnits F)
      (Plancherel.fieldOrderUnits_surjective F) Module.finrank_pos (DivisionCutoff.ord F D x)]
  refine ⟨c, hc, fun v ℓ w k hval => ?_⟩
  let f := cutoff π ℓ.val hn hsc ℓ.2 v
  let f' := c • DivisionCutoff.cutoff F D τ hPair.isAdmissible_right.1 w k
  have hconst : HasVanishingConstantTerms (f : G → ℂ) :=
    hasVanishingConstantTerms_cutoff π ℓ.val hn hsc ℓ.2 v
  refine ⟨hconst, ⟨cuspFormOrbitalVanishing F n hn μ f hconst, ?_⟩, ?_⟩
  rotate_left
  · -- the characters at the two cut-off coefficients
    have hTG : Character.distribution μ π hPair.isAdmissible f =
        (κ : ℂ) * (d : ℂ)⁻¹ * ℓ.val v :=
      Langlands.Representation.distribution_window_coefficient μ ηG hσG π hPair.isAdmissible hd
        (measurableSet_window_detOrd (F := F) (n := n)) hκG v ℓ f (fun _ => rfl)
    have hTD : Character.distribution ν τ hPair.isAdmissible_right
        (DivisionCutoff.cutoff F D τ hPair.isAdmissible_right.1 w k) =
        (κ : ℂ) * (((Module.finrank ℂ W : ℝ) / M.toReal : ℝ) : ℂ)⁻¹ * k.val w :=
      Langlands.Representation.distribution_window_coefficient ν ηD hσD τ
        hPair.isAdmissible_right hdD (measurableSet_window_ord (F := F) (D := D)) hκD w k _
        (fun _ => rfl)
    show Character.distribution μ π hPair.isAdmissible f =
      (-1) ^ (n - 1) * Character.distribution ν τ hPair.isAdmissible_right
        (c • DivisionCutoff.cutoff F D τ hPair.isAdmissible_right.1 w k)
    rw [map_smul, hTG, hTD, smul_eq_mul, hval]
    have hs2 : ((-1 : ℂ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (κ : ℂ) * (d : ℂ)⁻¹ * k.val w
        = ((-1 : ℂ) ^ (n - 1) * (-1) ^ (n - 1)) * ((M.toReal : ℂ)⁻¹ * M.toReal) *
            ((Module.finrank ℂ W : ℂ) * (Module.finrank ℂ W : ℂ)⁻¹) *
            ((κ : ℂ) * (d : ℂ)⁻¹ * k.val w) := by
          rw [hs2, inv_mul_cancel₀ hMr, mul_inv_cancel₀ hN, one_mul, one_mul, one_mul]
      _ = (-1) ^ (n - 1) * (c * ((κ : ℂ) *
            (((Module.finrank ℂ W : ℝ) / M.toReal : ℝ) : ℂ)⁻¹ * k.val w)) := by
          rw [Complex.ofReal_div, Complex.ofReal_natCast, inv_div]
          dsimp only [c, N]
          ring
  intro g x h μg _ _ νx _ _ σg σx hσg hσx hμν
  by_cases hg : g ∈ window detOrd n 0
  · have hx := h.mem_coefficientWindow_iff.mpr hg
    obtain ⟨θ, hθ, hformula⟩ :=
      generalLinearSupercuspidalCoefficientOrbital F n hn μQ π hsq hPair.isIrreducible hsc d hd g h.1
    obtain ⟨a, ha, -, haInt⟩ := hformula v ℓ
    obtain ⟨b, hb, -, hbInt⟩ := Langlands.Representation.compactCentralCoefficientOrbital
      Dˣ ν₁ τ hPair.isAdmissible_right.1 hPair.isIrreducible_right x w k
    have hθ' : θ = (-1 : ℂ) ^ (n - 1) * LinearMap.trace ℂ W (τ x⁻¹) :=
      hPair.character_eq h.inv hθ (hasCharacterValue_trace τ hPair.isAdmissible_right x⁻¹)
    have hfa (t : G) : a (QuotientGroup.mk t) = f (t⁻¹ * g * t) := by
      rw [ha]
      exact ((split_cutoff_conj π hsc hn v ℓ g t).trans (ite_eq_left hg)).symm
    have hfb (t : Dˣ) : c * b (QuotientGroup.mk t) = f' (t⁻¹ * x * t) := by
      change c * b (QuotientGroup.mk t) = c * DivisionCutoff.cutoff F D τ
        hPair.isAdmissible_right.1 w k (t⁻¹ * x * t)
      rw [hb, division_cutoff_conj, ite_eq_left hx]
    have hInt : (∫ q, a q ∂μQ) = ∫ q, c * b q ∂νQ := by
      rw [haInt, hθ', hval, integral_const_mul, hνQ, integral_smul_measure, hbInt, Complex.real_smul]
      dsimp only [c, N]
      field_simp [hMr, hN]
    obtain ⟨mG, mD, hmG, hmD, hmass, hpos, hfin⟩ :=
      exists_equal_mass_centralizerQuotients η hn h μg νx hμν
    have hZG := center_le_centralizer g
    have hZD := center_le_centralizer x
    have hηG : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZG)
        (Measure.map (splitCentralizerScalars g hn) η) = ηG :=
      map_scalarHaar_subgroupOf hZG _ sG (fun _ => rfl) η
    have hηD : Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hZD)
        (Measure.map (divisionCentralizerScalars x) η) = ηD :=
      map_scalarHaar_subgroupOf hZD _ sD (fun _ => rfl) η
    let : (Measure.map (splitCentralizerScalars g hn) η).IsMulRightInvariant :=
      isMulRightInvariant_map (splitCentralizerScalars g hn) η
    let : (Measure.map (divisionCentralizerScalars x) η).IsMulRightInvariant :=
      isMulRightInvariant_map (divisionCentralizerScalars x) η
    have hIG := integral_centerQuotient_eq_mass_mul_orbitalIntegral g
      hZG hηG hσG hσg hmG hfin (f : G → ℂ) f.continuous.measurable a hfa
    have hID := integral_centerQuotient_eq_mass_mul_orbitalIntegral x
      hZD hηD hσD hσx hmD (hmass ▸ hfin) (f' : Dˣ → ℂ) f'.continuous.measurable
      (fun q => c * b q) hfb
    change (∫ q, a q ∂μQ) = ∫ q, c * b q ∂νQ at hInt
    rw [hIG, hID, ← hmass] at hInt
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos hfin).ne') hInt
  · have hx : x ∉ window (DivisionCutoff.ord F D) (Module.finrank F D) 0 :=
      fun hx => hg (h.mem_coefficientWindow_iff.mp hx)
    rw [orbitalIntegral_zero_of_conjugates g σg _ (fun t => by
      exact (split_cutoff_conj π hsc hn v ℓ g t).trans (ite_eq_right hg)),
      orbitalIntegral_zero_of_conjugates x σx _ (fun t => by
      change c * DivisionCutoff.cutoff F D τ hPair.isAdmissible_right.1 w k (t⁻¹ * x * t) = 0
      rw [division_cutoff_conj, ite_eq_right hx, mul_zero])]

end Langlands.JacquetLanglands
