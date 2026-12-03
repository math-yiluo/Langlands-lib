import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Representation.Induction.CompactQuotientDuality

/-! # Modular characters of a local cover and its covered standard Levis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Measure Filter Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v w

private theorem modularCharacter_eq_of_surjective_proper
    {E : Type v} {G : Type w} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
    [IsTopologicalGroup E] [IsTopologicalGroup G] [LocallyCompactSpace E] [LocallyCompactSpace G]
    (q : E →* G) (hq : Continuous q) (hs : Function.Surjective q)
    (hc : ∀ C : Set G, IsCompact C → IsCompact (q ⁻¹' C)) (x : E) :
    modularCharacter (q x) = modularCharacter x := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure E := haar
  let ν : Measure G := μ.map q
  have hproper : Tendsto q (cocompact E) (cocompact G) :=
    hasBasis_cocompact.tendsto_right_iff.mpr fun C hC => (hc C hC).compl_mem_cocompact
  let : ν.IsHaarMeasure := isHaarMeasure_map μ q hq hs hproper
  have hcomm : (fun y : G => y * q x) ∘ q = q ∘ (fun y : E => y * x) := by
    funext y
    exact (map_mul q y x).symm
  have hmap : ν.map (· * q x) = modularCharacter x • ν := by
    change (μ.map q).map (· * q x) = _
    rw [Measure.map_map (measurable_mul_const (q x)) hq.measurable, hcomm,
      ← Measure.map_map hq.measurable (measurable_mul_const x)]
    change (Measure.map (· * x) (haar : Measure E)).map q = _
    rw [Induction.map_mul_right_haar_eq, Measure.map_smul _ hq.measurable.aemeasurable]
  change modularCharacterFun (q x) = _
  obtain ⟨f, hfcomp, hfpos, hf₁⟩ := exists_continuous_nonneg_pos (1 : G)
  have hν : (∫ y, f y ∂ν) ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfcomp hfpos hf₁).ne'
  apply NNReal.coe_injective
  rw [modularCharacterFun_eq_haarScalarFactor ν,
    haarScalarFactor_eq_integral_div _ _ f.continuous hfcomp hν, hmap, integral_smul_nnreal_measure]
  simp [NNReal.smul_def, hν]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

include hn in
/-- The modular character of the whole cover is trivial. -/
theorem kpCover_modularCharacter (x : σ.Extension) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    modularCharacter x = 1 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let _ : SecondCountableTopology (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F r
  exact (modularCharacter_eq_of_surjective_proper (projection σ) D.continuous_projection
    (projection_surjective σ) (fun _ => (isProperMap_projection σ D hn).isCompact_preimage) x).symm.trans
    (BaseChange.modularCharacterFun_generalLinear F r (projection σ x))

/-- A covered standard Levi is unimodular by the proper block projection to a product of general
linear groups. -/
theorem kpLevi_modularCharacter (J : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : LocallyCompactSpace (kpStandardLevi σ J) :=
      (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
    ∀ x : kpStandardLevi σ J, modularCharacter x = 1 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : LocallyCompactSpace (kpStandardLevi σ J) :=
    (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  intro x
  let B := kpRootShape r J
  let _ : ∀ i : Fin B.length, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let _ : ∀ i : Fin B.length, T2Space (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
  let _ : ∀ i : Fin B.length, SecondCountableTopology (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let q : kpStandardLevi σ J →* B.Levi F := coveredLeviBlockProjection B σ
  have hq : IsProperMap q := isProperMap_iff_isCompact_preimage.mpr
    ⟨continuous_coveredLeviBlockProjection σ D B, fun _ hC =>
      isCompact_preimage_coveredLeviBlockProjection σ D hn J hC⟩
  rw [← modularCharacter_eq_of_surjective_proper q hq.continuous
    (coveredLeviBlockProjection_surjective σ B) (fun _ => hq.isCompact_preimage),
    ProductMeasure.modularCharacter_pi]
  exact Finset.prod_eq_one (fun i _ => BaseChange.modularCharacterFun_generalLinear F
    (B.size i) (q x i))

end Langlands.KazhdanPatterson
