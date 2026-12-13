import Langlands.Covering.KazhdanPatterson.KPWindowWeylTerm
import Langlands.Covering.KazhdanPatterson.KPCentralFormalDegree
import Langlands.Covering.KazhdanPatterson.KPKazhdanDensityStatement
import Langlands.BaseChange.OrbitalCoefficientAverage
import Langlands.Representation.CompactCoefficient.SemisimplicityProof

/-! # Formal degree normalization of an elliptic test coefficient -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory _root_.Topology
open NormalizedTwoCocycle.Extension (inl projection)
open scoped ENNReal

attribute [local instance] trivialCoefficientAction

section Window

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection G))

local notation "E" => G.Extension
local notation "Q" => E ⧸ Subgroup.center E

/-- Normalize Haar measure upstairs so the window pushes forward to the given measure. -/
theorem exists_haar_kpWindowCentralMeasure (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace E := borel E
    letI : MeasurableSpace Q := borel Q
    ∀ (ν : Measure Q) [ν.IsHaarMeasure], ∃ μ : Measure E,
      μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧ kpWindowCentralMeasure G μ = ν := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology G D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have hZ : IsClosed (Subgroup.center E : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro ν _
  let μ₀ : Measure E := Measure.haar
  let ν₀ := kpWindowCentralMeasure G μ₀
  have : ν₀.IsHaarMeasure := isHaarMeasure_map_kpDeterminantWindow G D hr hn μ₀
  let c := Measure.haarScalarFactor ν ν₀
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν ν₀).ne'
  let μ := (c : ℝ≥0∞) • μ₀
  have hμ : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul μ₀ (ENNReal.coe_ne_zero.mpr hc)
    ENNReal.coe_ne_top
  refine ⟨μ, hμ, Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter G D hn) μ, ?_⟩
  have hq : Measurable (QuotientGroup.mk : E → Q) := QuotientGroup.continuous_mk.measurable
  unfold kpWindowCentralMeasure μ
  rw [Measure.restrict_smul, Measure.map_smul _ hq.aemeasurable]
  exact (Measure.isMulLeftInvariant_eq_smul ν ν₀).symm

end Window

section Coefficient

variable {E : Type} [Group E] [TopologicalSpace E] {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ E V) (d : ℝ) (v : V) (ℓ : SmoothDual π)

/-- The conjugate coefficient scaled by formal degree. -/
def ellipticTestCoefficient (g : E) : ℂ := (d : ℂ) * star (ℓ.val (π g v))

theorem continuous_ellipticTestCoefficient [IsTopologicalGroup E] (hπ : IsAdmissible π) :
    Continuous (ellipticTestCoefficient π d v ℓ) := by
  have h : Continuous fun g => ℓ.val (π g v) :=
    ((Hecke.orbitMap_locallyConstant π (hπ.1 v)).comp ℓ.val).continuous
  exact continuous_const.mul h.star

theorem ellipticTestCoefficient_anti (z : E) (a : ℂˣ) (ha : ‖(a : ℂ)‖ = 1)
    (hz : ∀ w, π z w = (a : ℂ) • w) (g : E) :
    ellipticTestCoefficient π d v ℓ (z * g) = (a⁻¹ : ℂˣ) * ellipticTestCoefficient π d v ℓ g := by
  have hs : star (a : ℂ) = (↑a⁻¹ : ℂ) := by
    apply mul_right_cancel₀ a.ne_zero
    change (starRingEnd ℂ) (a : ℂ) * (a : ℂ) = _
    rw [Complex.conj_mul', ha, Complex.ofReal_one, one_pow, Units.inv_mul]
  unfold ellipticTestCoefficient
  rw [map_mul, Module.End.mul_apply, hz, map_smul, smul_eq_mul, star_mul, hs]
  ring

/-- Normalize the vector and functional without a choice of invariant form. -/
theorem exists_normalized_ellipticTestCoefficient_pair [IsTopologicalGroup E] [T2Space E]
    [LocallyCompactSpace E] [TotallyDisconnectedSpace E] (hπ : IsAdmissible π)
    (hi : π.IsIrreducible) : ∃ (w : V) (l : SmoothDual π), l.val w = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ E) π.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨l, hl, _, hlw⟩ := CompactCoefficientSemisimplicity.exists_smooth_dual_separating
    π hπ.1 ⊥ (by change w ∉ (⊥ : Submodule ℂ V); simpa only [Submodule.mem_bot] using hw)
  refine ⟨(l w)⁻¹ • w, ⟨l, hl⟩, ?_⟩
  change l ((l w)⁻¹ • w) = 1
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlw]

variable [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
  [TotallyDisconnectedSpace E] [SecondCountableTopology E]
  [MeasurableSpace (E ⧸ Subgroup.center E)] [BorelSpace (E ⧸ Subgroup.center E)]

/-- Local integrability with bounded orbital norms and continuity of the orbital average
suffice for the normalized conjugate coefficient to realize the conjugate character. -/
theorem integral_ellipticTestCoefficient_centralConj
    (μ : Measure (E ⧸ Subgroup.center E)) [SFinite μ] (hd : IsCentralFormalDegree μ π d)
    (hπ : IsAdmissible π) (hv : ℓ.val v = 1) {γ : E} {c : ℂ}
    (hc : HasCharacterValue π hπ γ c) :
    letI : MeasurableSpace E := borel E
    ∀ (μG : Measure E) [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
    let o := fun x q => ℓ.val (π (centralConj x q) v)
    ∀ (U : Set E), IsOpen U → γ ∈ U → ∀ B : ℝ,
      (∀ x ∈ U, Integrable (o x) μ ∧ ∫ q, ‖o x q‖ ∂μ ≤ B) →
      ContinuousAt (fun x => ∫ q, o x q ∂μ) γ →
      (∫ q, ellipticTestCoefficient π d v ℓ (centralConj γ q) ∂μ) = star c := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μG _ _ o U hU hγ B hB hcont
  have he := integral_orbitalCoefficient_eq_of_tendsto μ μG hπ hd v ℓ (hc μG) o
    (fun _ _ => rfl) hU hγ hB hcont
  have hd0 := Complex.ofReal_ne_zero.mpr hd.1.ne'
  change (∫ q, (d : ℂ) * star (o γ q) ∂μ) = _
  have hstar : (∫ q, star (o γ q) ∂μ) = star (∫ q, o γ q ∂μ) := integral_conj
  rw [integral_const_mul, hstar, he, hv, mul_one, star_mul, star_inv₀,
    show star (d : ℂ) = (d : ℂ) from Complex.conj_ofReal d, mul_comm (star c), ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]

end Coefficient

end Langlands.KazhdanPatterson
