import Langlands.Analysis.Local.QuotientIntegralSupport
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizer
import Langlands.Covering.KazhdanPatterson.KPIntegralStarOrbitSupport

/-! # Restriction of the integral orbital identity to the finite-order centralizer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange (glCentralizer glCentralizer_eq_centralizer glCentralizer_mul_comm
  leftQuotient_borelSpace leftQuotientMeasurableSpace glMeasurableSpace glBorelSpace)
open CharZeroLocalField (residueChar)
open GeneralLinearGroup (integralSubgroup)
open MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal

attribute [local instance] trivialCoefficientAction glMeasurableSpace glBorelSpace
  leftQuotient_borelSpace LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_secondCountableTopology
attribute [local instance high] leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

local notation "G" => GeneralLinear (r + 1) F
local notation "K" => integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F)

/-- The identity on the relative left quotient of the centralizer of the power of the
finite-order part by the centralizer of the original element. -/
def KPIntegralCentralizerIdentity
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : rootsOfUnity n F →* ℂˣ) (g s : G) : Prop :=
  let T := glCentralizer g
  let M := glCentralizer (s ^ n)
  let R := relativeLeftQuotientMap T M 1
  ∀ ν : Measure (LeftQuotient (T.subgroupOf M)), ν.Regular →
    (∀ m : M, MeasurePreserving (rightTranslate (T.subgroupOf M) m) ν ν) →
      (kpWeylDiscriminantFactor (g ^ n) : ℂ) *
          (∫ q, kpCoveredIntegralStarOrbitFunction hn κ H c D ε g (R q) ∂ν) =
        (kpWeylDiscriminantFactor g : ℂ) *
          (∫ q, twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction (R q) ∂ν)

/-- On the regular-power locus, the ambient integral unit identity follows from
its restriction to the finite-order centralizer with a two-sided Haar measure. -/
theorem kpHeckeIntegralIdentity_integralUnit_of_centralizer
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : rootsOfUnity n F →* ℂˣ) (hD : D.base.toSubgroup = K)
    {g s u : G} (hg : g ∈ K) (h : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n))
    (hHaar : ∃ μ : Measure (glCentralizer (s ^ n)), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant)
    (hlocal : KPIntegralCentralizerIdentity hn κ H c D ε g s) :
    KPHeckeIntegralIdentity (κ.pointwiseMul (determinantTwist H c)) kpIntegralUnitFunction
      (kpCoveredIntegralUnitFunction _ D ε) g (kpTwistedStarMap hn κ H c g) := by
  let τ := κ.pointwiseMul (determinantTwist H c)
  let T := glCentralizer g
  let M := glCentralizer (s ^ n)
  let L := T.subgroupOf M
  have hTM : T ≤ M := glCentralizer_le_pow_jordanPart h n
  have hT : IsClosed (T : Set G) := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id g
  have hM : IsClosed (M : Set G) := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id (s ^ n)
  have hL : IsClosed (L : Set M) := hT.preimage continuous_subtype_val
  let : LocallyCompactSpace T := hT.locallyCompactSpace
  let : LocallyCompactSpace M := hM.locallyCompactSpace
  let : LocallyCompactSpace L := hL.locallyCompactSpace
  let : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology (T : Set G)
  let : SecondCountableTopology M := TopologicalSpace.Subtype.secondCountableTopology (M : Set G)
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology (L : Set M)
  let : LocallyCompactSpace (LeftQuotient M) := leftQuotient_locallyCompactSpace M
  let : SecondCountableTopology (LeftQuotient M) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap M)
  have hTpow : T ≤ glCentralizer (g ^ n) := by
    intro x hx
    change x ∈ glCentralizer g at hx
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    exact (show Commute x g from hx).pow_right n
  let μG : Measure G := Measure.haar
  let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  let : μG.IsMulRightInvariant := BaseChange.generalLinear_haar_rightInvariant F (r + 1) μG
  let μT : Measure T := Measure.haar
  let : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT
  let : μT.IsMulRightInvariant := ⟨fun x => by
    have he : (· * x) = (x * ·) := funext fun y => Subtype.ext
      (congrArg (fun z : glCentralizer (g ^ n) => z.val)
        (glCentralizer_mul_comm hreg ⟨y.val, hTpow y.property⟩ ⟨x.val, hTpow x.property⟩))
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨μM, hμM, hμMr⟩ := hHaar
  let : μM.IsHaarMeasure := hμM
  let : μM.IsMulRightInvariant := hμMr
  let : μM.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μM
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hTM
  let μL := Measure.map e.symm μT
  let : μL.IsHaarMeasure := e.symm.isHaarMeasure_map μT
  let : μL.IsMulRightInvariant := isMulRightInvariant_map e.symm μT
  let : μL.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μL
  have hmap : Measure.map e μL = μT := by
    change Measure.map e (Measure.map e.symm μT) = μT
    have he : Measurable (⇑e) := e.continuous.measurable
    have he' : Measurable (⇑e.symm) := e.symm.continuous.measurable
    rw [Measure.map_map he he']
    simp
  obtain ⟨ν₀, hν₀⟩ := compatibleMeasureExists T hT μG μT
  obtain ⟨νM, hνM⟩ := compatibleMeasureExists M hM μG μM
  obtain ⟨νL, hνL⟩ := compatibleMeasureExists L hL μM μL
  let : ν₀.Regular := hν₀.regular
  let : νM.Regular := hνM.regular
  have hKopen : IsOpen (K : Set G) := by
    rw [← hD]
    exact D.base.isOpen
  have hKcompact : IsCompact (D.base : Set G) := by
    change IsCompact (D.base.toSubgroup : Set G)
    rw [hD]
    exact GeneralLinearGroup.isCompact_integralSubgroup _ _
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  let f := twistedOrbitFunction (MonoidHom.id G) g kpIntegralUnitFunction
  let ft := kpCoveredIntegralStarOrbitFunction hn κ H c D ε g
  have hfK (k : D.base) (q : LeftQuotient T) : f (rightTranslate T k.val q) = f q :=
    kpIntegralOrbitFunction_rightTranslate g k.val (hD ▸ k.property) q
  have hord := (quotientIntegralSupport hTM hT hM hmap hν₀ hνM hνL D.base hKcompact f
    (continuous_kpIntegralOrbitFunction g hKopen).stronglyMeasurable
    (kpIntegralOrbitFunction_support (n := n) D.base hD hg h) hfK).2
  have hcov := (quotientIntegralSupport hTM hT hM hmap hν₀ hνM hνL D.base hKcompact ft
    (continuous_kpCoveredIntegralStarOrbitFunction hn κ H c D ε g).stronglyMeasurable
    (kpCoveredIntegralStarOrbitFunction_support hn κ H c D ε hD hg h)
    (kpCoveredIntegralStarOrbitFunction_rightTranslate hn κ H c D ε g)).2
  have h0 : (kpWeylDiscriminantFactor (g ^ n) : ℂ) *
        coverOrbitalIntegral τ g (kpTwistedStarMap hn κ H c g) ν₀
          (kpCoveredIntegralUnitFunction τ D ε) =
      (kpWeylDiscriminantFactor g : ℂ) * orbitalIntegral g ν₀ kpIntegralUnitFunction := by
    have hcov' : coverOrbitalIntegral τ g (kpTwistedStarMap hn κ H c g) ν₀
        (kpCoveredIntegralUnitFunction τ D ε) = ∫ q, ft q ∂ν₀ :=
      coverOrbitalIntegral_eq_integral_coverOrbitFunction τ g (kpTwistedStarMap hn κ H c g) _ _ _
    change (kpWeylDiscriminantFactor (g ^ n) : ℂ) * _ =
      (kpWeylDiscriminantFactor g : ℂ) * (∫ q, f q ∂ν₀)
    rw [hcov', hcov, hord]
    let d : ℂ := (νM.real (compactOpenQuotientOrbit M D.base) : ℝ)
    have he := hlocal νL hνL.regular hνL.right_invariant
    simp only [Complex.real_smul]
    change (kpWeylDiscriminantFactor (g ^ n) : ℂ) * (d * _) =
      (kpWeylDiscriminantFactor g : ℂ) * (d * _)
    rw [mul_left_comm _ d, mul_left_comm _ d]
    exact congrArg (d * ·) he
  intro ν hν hright
  by_cases hzero : ν = 0
  · simp [hzero, coverOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral]
  let : ν.Regular := hν
  obtain ⟨a, ha, rfl⟩ := exists_pos_smul_eq_of_rightInvariant_quotient T hT μT ν ν₀
    hzero hν₀.nonzero hright hν₀.right_invariant
  unfold coverOrbitalIntegral orbitalIntegral twistedOrbitalIntegral at h0 ⊢
  simp only [integral_smul_measure, ENNReal.toReal_ofReal ha.le, Complex.real_smul]
  simpa only [mul_left_comm _ (a : ℂ)] using congrArg ((a : ℂ) * ·) h0

end Langlands.KazhdanPatterson
