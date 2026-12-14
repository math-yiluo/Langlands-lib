import Langlands.BaseChange.Unitary.SimilitudeRealOrbitalFactors
import Langlands.BaseChange.Unitary.SimilitudeRealOrbitalComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeInfiniteConjugacyProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Constructing the real orbital factors with a prescribed centralizer measure -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3500
set_option quotPrecheck false

open MeasureTheory MeasureTheory.Measure Topology Langlands.QuotientIntegration
open Langlands.TraceFormula
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Measures

variable {X R K : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [CommGroup R] [TopologicalSpace R] [LocallyCompactSpace R]
  [Group K] [TopologicalSpace K] [CompactSpace K]

/-- On a closed subgroup of the product, the preimage of a compact scalar
neighborhood has finite positive mass and the same left and right translates. -/
private theorem right_invariant (e : X →* R × K) (he : IsClosedEmbedding e)
    (μ : Measure X) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  constructor
  intro g
  obtain ⟨V, hV, h1⟩ := exists_compact_mem_nhds (1 : R)
  let U := e ⁻¹' (V ×ˢ Set.univ)
  have hU : IsCompact U := he.isCompact_preimage (hV.prod isCompact_univ)
  have hp : μ U ≠ 0 := by
    apply (measure_pos_of_mem_nhds μ (x := (1 : X)) _).ne'
    have h : V ∈ 𝓝 (e 1).1 := by simpa using h1
    exact Filter.mem_of_superset ((he.continuous.fst.continuousAt).preimage_mem_nhds h)
      (fun x hx => ⟨hx, Set.mem_univ _⟩)
  have hf : μ U ≠ ∞ := hU.measure_ne_top
  have hpre : (· * g) ⁻¹' U = (g * ·) ⁻¹' U := by
    ext x
    simp only [U, Set.mem_preimage, Set.mem_prod, map_mul, Prod.fst_mul, Set.mem_univ,
      and_true, mul_comm (e x).1]
  have hmass : Measure.map (· * g) μ U = μ U := by
    rw [Measure.map_apply (measurable_mul_const g) hU.measurableSet, hpre,
      ← Measure.map_apply (measurable_const_mul g) hU.measurableSet, map_mul_left_eq_self]
  have hc := Measure.isMulLeftInvariant_eq_smul (Measure.map (· * g) μ) μ
  rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hmass
  have h : (haarScalarFactor (Measure.map (· * g) μ) μ : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right hp hf).mp hmass
  rw [hc, show haarScalarFactor (Measure.map (· * g) μ) μ = 1 by exact_mod_cast h, one_smul]

private theorem orbital_measures (a : X ≃ₜ* R × K) (σ : X →* X) (hσ : Continuous σ)
    (μ : Measure X) [μ.IsHaarMeasure] (x : X) (ν : Measure (twistedCentralizer σ x))
    [ν.IsHaarMeasure] :
    ∃ m : SimilitudeLocalOrbitalMeasures σ μ, m.centralizer x = ν := by
  classical
  let := right_invariant a.toMonoidHom a.toHomeomorph.isClosedEmbedding μ
  let _ (z : X) : LocallyCompactSpace (twistedCentralizer σ z) :=
    (isClosed_twistedCentralizer σ hσ z).locallyCompactSpace
  let _ (z : X) : SecondCountableTopology (twistedCentralizer σ z) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let M : ∀ z, Measure (twistedCentralizer σ z) := Function.update
    (fun z => (Measure.haar : Measure (twistedCentralizer σ z))) x ν
  have he : M x = ν := Function.update_self _ _ _
  have hM (z : X) : (M z).IsHaarMeasure := by
    by_cases hz : z = x
    · subst z
      rw [he]
      infer_instance
    · unfold M
      rw [Function.update_of_ne hz]
      infer_instance
  have hr (z : X) : (M z).IsMulRightInvariant :=
    right_invariant (a.toMonoidHom.comp (twistedCentralizer σ z).subtype)
      (a.toHomeomorph.isClosedEmbedding.comp (isClosed_twistedCentralizer σ hσ z).isClosedEmbedding_subtypeVal)
      (M z)
  have hv (z : X) : CompatibleMeasureExists (twistedCentralizer σ z) μ (M z) :=
    compatibleMeasureExists _ (isClosed_twistedCentralizer σ hσ z) μ (M z)
  exact ⟨⟨inferInstance, inferInstance, M, hM, hr, fun z => (hv z).choose,
    fun z => (hv z).choose_spec⟩, he⟩

end Measures

end Langlands.BaseChange.Unitary

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.Global.PositiveRealTorus Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped BigOperators CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.BaseChange.Unitary

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "X" => InfiniteAdelicGroupPoints k G
local notation "Y" => InfiniteAdelicGroupPoints k H
local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "j" => GroupScheme.affinePointsTarget G (AffineWeil.unit k L G) A
local notation "θ" => GroupScheme.affinePointsTarget H (unitGaloisAut k L G D.generator).asIso.hom A
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "T" => Gm (Spec (CommRingCat.of k))

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    MeasurableSpace (InfiniteAdelicGroupPoints k J) := borel _

private local instance (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left] :
    BorelSpace (InfiniteAdelicGroupPoints k J) := ⟨rfl⟩

set_option maxHeartbeats 2600000 in
/-- Use the given ordinary measure and its transport to the twisted side. -/
theorem similitudeRealOrbitalFactors : SimilitudeRealOrbitalFactors D := by
  intro d d' S U W f φ a hd hmatch g y hy
  dsimp only
  intro ν hν
  let x := infinite k G (rational k G g)
  let b := infinite k H y
  obtain ⟨c, e, hc, he⟩ := (similitudeInfiniteConjugacy D g).2 y hy a
  let := U.infiniteHaar
  let := W.infiniteHaar
  have hσ : Continuous θ := (H).continuous_affinePointsTarget A
    (unitGaloisAut k L G D.generator).asIso.hom
  let : (Measure.map e ν).IsHaarMeasure := e.isHaarMeasure_map ν
  obtain ⟨m, hm⟩ := orbital_measures a.base.coordinates (MonoidHom.id X) continuous_id
    U.infiniteMeasure x ν
  obtain ⟨m', hm'⟩ := orbital_measures a.extension.coordinates θ hσ W.infiniteMeasure b
    (Measure.map e ν)
  have h : Measure.map e (m.centralizer x) = m'.centralizer b := by rw [hm, hm']
  exact ⟨m, m', c, e, hc, he, hm, h,
    similitudeRealOrbitalComparison D d d' a hd hmatch m m' x b c e hc he h⟩

end Global

end Langlands.BaseChange.Unitary
