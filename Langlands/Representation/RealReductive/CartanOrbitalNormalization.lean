import Langlands.Analysis.Local.FiniteIndexAbelianHaar
import Langlands.Analysis.Local.QuotientFiniteFiber
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.VectorFiltrationHaarModulusProof
import Langlands.Representation.RealReductive.CartanSubgroupProof
import Langlands.Representation.RealReductive.CartanWeylFibres
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.WeylIntegrationStatement
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Cartan and full-centralizer orbital measures -/

noncomputable section

open Function Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
  MeasureTheory.Measure Set
open scoped ENNReal Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "Z₀" => twistedCentralizer (MonoidHom.id R.zeroGroup)

theorem isMulRightInvariant_cartanSubgroup_haar {h : LieSubalgebra ℝ R.lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] : μH.IsMulRightInvariant := by
  refine ⟨fun s => ?_⟩
  have he : (· * s) = fun t => s * t := funext fun t =>
    Subtype.ext (R.commute_of_mem_cartanSubgroup hR hh t.property s.property).eq
  rw [he, map_mul_left_eq_self]

/-- Every regular element admits data for its full-centralizer orbital integral. -/
theorem nonempty_orbitalMeasureData_of_isRegular (hR : R.IsConnectedRealPoints)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {γ : R.zeroGroup}
    (hγ : R.IsRegular (γ : G)) : Nonempty (OrbitalMeasureData μ γ) := by
  let Z := Z₀ γ
  let h := R.fixedSubalgebra (γ : G)
  let H := R.cartanSubgroup h
  obtain ⟨hh, -, -, -, hindex⟩ :=
    (cartanSubgroupStatement A G R hR).2.2.1.2.2 γ hγ
  let : T2Space G := R.t2Space
  have hZeq : Z = Subgroup.centralizer {γ} := twistedCentralizer_id γ
  have hZc : IsClosed (Z : Set R.zeroGroup) := by
    rw [hZeq]
    exact isClosed_centralizer _
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace Z := hZc.locallyCompactSpace
  let : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology _
  let L := H.subgroupOf Z
  let : L.FiniteIndex := ⟨by
    change H.relIndex Z ≠ 0
    rw [hZeq]
    exact hindex⟩
  have hLc : IsClosed (L : Set Z) :=
    (R.isClosed_cartanSubgroup h).preimage continuous_subtype_val
  let μZ : Measure Z := haar
  let : μZ.IsMulRightInvariant :=
    Langlands.ModularCharacter.isMulRightInvariant_of_finiteIndex_commutative L hLc
      (fun x hx y hy => Subtype.ext (R.commute_of_mem_cartanSubgroup hR hh hx hy).eq) μZ
  let : μ.IsMulRightInvariant :=
    R.isMulRightInvariant_zeroGroup_haar (connectedRealPointsInnerType A G R hR) μ
  obtain ⟨νZ, hνZ⟩ := compatibleMeasureExists Z hZc μ μZ
  exact ⟨{ centralizer := μZ
           haar := inferInstance
           rightInvariant := inferInstance
           quotient := νZ
           compatible := hνZ }⟩

/-- At a regular point of a Cartan, the two orbital integrals differ by the positive finite
mass of the Cartan quotient of its centralizer. The same factor compares their Haar masses. -/
theorem exists_cartanOrbital_normalization (hR : R.IsConnectedRealPoints)
    {h : LieSubalgebra ℝ R.lieAlgebra} (hh : R.IsCartanSubalgebra h)
    {t : R.cartanSubgroup h} (ht : R.IsRegular (t : G))
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (m : OrbitalMeasureData μ (t : R.zeroGroup))
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ m.centralizer univ = c * μH univ ∧
      ∀ F : R.zeroGroup → ℂ, Continuous F →
        (∫ q, F (R.cartanConjOrbit hR hh (q, t)) ∂ν) =
          (c.toReal : ℂ) * orbitalIntegralOn m F := by
  let γ : R.zeroGroup := t
  let H := R.cartanSubgroup h
  let Z := Z₀ γ
  let : T2Space G := R.t2Space
  have hZeq : Z = Subgroup.centralizer {γ} := twistedCentralizer_id γ
  have hZc : IsClosed (Z : Set R.zeroGroup) := by
    rw [hZeq]
    exact isClosed_centralizer _
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup h
  have hHZ : H ≤ Z := by
    rw [hZeq]
    exact fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR hh hx t.property).eq
  have hindex : H.relIndex Z ≠ 0 := by
    rw [hZeq]
    change (R.cartanSubgroup h).relIndex (Subgroup.centralizer {γ}) ≠ 0
    rw [R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR ht hh t.property]
    exact R.relIndex_cartanSubgroup_fixedSubalgebra_ne_zero hR ht
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace Z := hZc.locallyCompactSpace
  let : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace H := hHc.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  let L := H.subgroupOf Z
  have hLc : IsClosed (L : Set Z) := hHc.preimage continuous_subtype_val
  let : LocallyCompactSpace L := hLc.locallyCompactSpace
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace (LeftQuotient L) := borel _
  let : BorelSpace (LeftQuotient L) := ⟨rfl⟩
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hHZ
  let μL : Measure L := μH.map e.symm
  let : μL.IsHaarMeasure := e.symm.isHaarMeasure_map μH
  let : μL.IsMulRightInvariant := isMulRightInvariant_map e.symm μH
  let : m.centralizer.IsHaarMeasure := m.haar
  let : m.centralizer.IsMulRightInvariant := m.rightInvariant
  obtain ⟨νL, hνL⟩ := compatibleMeasureExists L hLc m.centralizer μL
  have hμL : MeasurePreserving (Subgroup.subgroupOfEquivOfLe hHZ) μL μH := by
    have he : Measurable (e : L → H) := e.continuous.measurable
    have he' : Measurable (e.symm : H → L) := e.symm.continuous.measurable
    refine ⟨he, ?_⟩
    change (μH.map e.symm).map e = μH
    rw [Measure.map_map he he',
      show (e : L → H) ∘ (e.symm : H → L) = id from funext e.apply_symm_apply, Measure.map_id]
  let : Finite (LeftQuotient L) := by
    let := Subgroup.index_ne_zero_iff_finite.mp hindex
    exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel L).symm
  let : νL.Regular := hνL.regular
  have hfin : νL univ ≠ ∞ := isCompact_univ.measure_lt_top.ne
  refine ⟨νL univ, Measure.measure_univ_ne_zero.mpr hνL.nonzero, hfin, ?_, ?_⟩
  · have hmass := hνL.lintegral_eq_lintegral_quotientAverageENNReal hLc
      (fun _ => 1) measurable_const
    rw [lintegral_one] at hmass
    have hconst (q : LeftQuotient L) : quotientAverageENNReal L μL (fun _ => 1) q = μH univ := by
      obtain ⟨z, rfl⟩ := Quotient.exists_rep q
      rw [quotientAverageENNReal_mk, lintegral_one]
      simpa only [preimage_univ] using
        hμL.measure_preimage (s := (univ : Set H)) MeasurableSet.univ.nullMeasurableSet
    simpa only [hconst, lintegral_const, mul_comm] using hmass
  intro F hF
  let FZ := twistedOrbitFunction (MonoidHom.id R.zeroGroup) γ F
  have hFZ : Continuous FZ := (leftQuotient_isOpenQuotientMap Z).isQuotientMap.continuous_iff.mpr
    (hF.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  let p := leftQuotientProjection hHZ
  have hcomp (q : LeftQuotient H) : F (R.cartanConjOrbit hR hh (q, t)) = FZ (p q) := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [R.cartanConjOrbit_mk]
    rfl
  have hmap := IsCompatible.map_leftQuotientProjection hHZ hZc hHc hμL
    m.compatible hν hνL hfin
  simp_rw [hcomp]
  rw [← integral_map (continuous_leftQuotientProjection hHZ).measurable.aemeasurable
      hFZ.aestronglyMeasurable, hmap, integral_smul_measure, Complex.real_smul]
  rfl

end Langlands.RealReductive.RealReductiveGroup
