import Langlands.Endoscopy.LieKernel.Regular
import Langlands.Endoscopy.LieKernel.AmbientExponential
import Langlands.Endoscopy.LieKernel.OrbitMeasures
import Langlands.Endoscopy.LieKernel.CartanExponentialProof

/-! # The normalization factors from the exponential comparisons -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
  NNReal ENNReal

universe u

namespace RegularNormalization

/-- Proportional measures with a set of finite nonzero mass have equal factors. -/
theorem smul_cancel {α : Type*} [MeasurableSpace α] {m₁ : Measure α} {S : Set α}
    (h0 : m₁ S ≠ 0) (hi : m₁ S ≠ ∞) {c d : ℝ≥0∞} (h : c • m₁ = d • m₁) : c = d := by
  have hS := congrArg (fun m₂ : Measure α => m₂ S) h
  simp only [Measure.smul_apply, smul_eq_mul] at hS
  rw [mul_comm c, mul_comm d] at hS
  exact (ENNReal.mul_right_inj h0 hi).mp hS

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Two Haar measures on a regular centralizer differ by a positive factor. -/
theorem torus_ratio {x : Space G} (hS : IsClosed (torus G x : Set (rationalPoints G)))
    (m₁ m₂ : Measure (torus G x)) [m₁.IsHaarMeasure] [m₂.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ m₁ = (c : ℝ≥0∞) • m₂ := by
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have : LocallyCompactSpace (torus G x) := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology (torus G x) :=
    hS.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  refine ⟨Measure.haarScalarFactor m₁ m₂, Measure.haarScalarFactor_pos_of_isHaarMeasure m₁ m₂, ?_⟩
  rw [← ENNReal.smul_def]
  exact Measure.isMulLeftInvariant_eq_smul m₁ m₂

/-- The pushforward of a Haar measure on a regular centralizer to the rational points has
a set of finite nonzero mass. -/
theorem torus_test {x : Space G} (hS : IsClosed (torus G x : Set (rationalPoints G)))
    (m₁ : Measure (torus G x)) [m₁.IsHaarMeasure] :
    ∃ S : Set (rationalPoints G), m₁.map Subtype.val S ≠ 0 ∧ m₁.map Subtype.val S ≠ ∞ := by
  let := rationalPoint_locallyCompactSpace F G
  have : LocallyCompactSpace (torus G x) := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : torus G x)
  have he : MeasurableEmbedding (Subtype.val : torus G x → rationalPoints G) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  refine ⟨Subtype.val '' K, ?_, ?_⟩
  · rw [he.map_apply, Set.preimage_image_eq _ Subtype.val_injective]
    exact (Measure.measure_pos_of_mem_nhds m₁ hKn).ne'
  · rw [he.map_apply, Set.preimage_image_eq _ Subtype.val_injective]
    exact hK.measure_lt_top.ne

/-- The regular Lie centralizer is a locally compact space on which every additive Haar
measure has a set of finite nonzero mass. -/
theorem cartan_test (x : Space G) :
    ∃ W : Set (Cartan G x), ∀ m : Measure (Cartan G x), m.IsAddHaarMeasure →
      m W ≠ 0 ∧ m W ≠ ∞ := by
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hC := CartanExponentialProof.cartan_closed (G := G) x
  have : LocallyCompactSpace (Cartan G x) := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨W, -, -, -, -, hW⟩ :=
    CartanExponentialProof.exists_small (L := Cartan G x) isOpen_univ isOpen_univ trivial trivial
  exact ⟨W, hW⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- Positive finite multiples of additive Haar measures on a Lie centralizer are additive
Haar measures. -/
theorem cartan_smul (x : Space G) (m₁ : Measure (Cartan G x)) [m₁.IsAddHaarMeasure]
    {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ∞) : (c • m₁).IsAddHaarMeasure := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : MeasurableConstVAdd (Cartan G x) (Cartan G x) :=
    ⟨fun c => (continuous_const.add continuous_id : Continuous fun v : Cartan G x => c + v).measurable⟩
  exact Measure.IsAddHaarMeasure.smul m₁ h0 ht

/-- Conjugation by a rational point is measurable on a regular centralizer. -/
theorem conj_aemeasurable {x : Space G} (g : rationalPoints G) (m₁ : Measure (torus G x)) :
    AEMeasurable (fun t : torus G x => g * t.val * g⁻¹) m₁ :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable.aemeasurable

end RegularNormalization

open RegularNormalization in
/-- The normalization half follows from local constancy of the rational torus class on the
regular locus, the ambient exponential scale and the coherent orbit measures of torus
scale one. -/
theorem RegularNormalization.normalization_of_inputs (hR : RegularLocusStatement.{u})
    (hA : AmbientExponentialExistsStatement.{u}) (hO : OrbitMeasuresStatement.{u}) :
    NormalizationStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ P hcoh
  -- The ambient factor.
  have hdx : P.dx.IsAddHaarMeasure := by
    have := IsModuleTopology.isTopologicalAddGroup F (Space G)
    have := locallyCompactSpace_of_finiteDimensional F (Space G)
    have := secondCountableTopology_of_finiteDimensional F (Space G)
    have := compactOpenExhaustion_of_finiteDimensional F (Space G)
    exact isAddHaarMeasure_selfDualMeasure
      (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
  obtain ⟨a, ⟨ha, hamb⟩, hau⟩ := hA G hG P.dg P.dx hdx
  -- Coherent measures of torus scale one for the self-dual centralizer measures.
  obtain ⟨m, hmcoh, hm⟩ := (hO G hG ψ P.pairing).2 P.dg
  have hZ : ∀ x (hx : Regular G x), (P.dZ x).IsAddHaarMeasure := fun x hx => (hm x hx).1
  have hmE : ∀ x (hx : Regular G x), CartanExponential G x (P.dZ x) (m x hx).dh :=
    fun x hx => (hm x hx).2
  -- The toral factor is the ratio of the given torus measure to the one of scale one.
  have hratio : ∀ x (hx : Regular G x), ∃ c : ℝ≥0, 0 < c ∧
      (P.measures x hx).dh = (c : ℝ≥0∞) • (m x hx).dh :=
    fun x hx => torus_ratio (P.measures x hx).closed _ _
  have htoral : ∀ x (hx : Regular G x) (c : ℝ≥0),
      (P.measures x hx).dh = (c : ℝ≥0∞) • (m x hx).dh →
      CartanExponential G x ((c : ℝ≥0∞) • P.dZ x) (P.measures x hx).dh := by
    intro x hx c hc
    rw [hc]
    exact (cartanExponentialExists G x hx).2.2 _ _ (hmE x hx) c
  have hb : ∀ (N : P.Normalization) x (hx : Regular G x) (c : ℝ≥0), 0 < c →
      (P.measures x hx).dh = (c : ℝ≥0∞) • (m x hx).dh → N.b x = c := by
    intro N x hx c hc0 hc
    have := hZ x hx
    have hu := (cartanExponentialExists G x hx).1 (P.measures x hx).dh inferInstance
    have h1 : (ENNReal.ofReal (N.b x) • P.dZ x).IsAddHaarMeasure :=
      cartan_smul x (P.dZ x) (ENNReal.ofReal_pos.mpr (N.toralPositive x hx)).ne'
        ENNReal.ofReal_ne_top
    have h2 : ((c : ℝ≥0∞) • P.dZ x).IsAddHaarMeasure :=
      cartan_smul x (P.dZ x) (ENNReal.coe_ne_zero.mpr hc0.ne') ENNReal.coe_ne_top
    have heq := hu.unique ⟨h1, N.toral x hx⟩ ⟨h2, htoral x hx c hc⟩
    obtain ⟨W, hW⟩ := cartan_test (G := G) x
    have h3 := congrArg ENNReal.toReal (smul_cancel (hW _ (hZ x hx)).1 (hW _ (hZ x hx)).2 heq)
    rwa [ENNReal.toReal_ofReal (N.toralPositive x hx).le, ENNReal.coe_toReal] at h3
  -- Coherence of both systems makes the ratio constant on torus classes.
  have hconj : ∀ x y (hx : Regular G x) (hy : Regular G y) g, SendsTorus G x y g →
      ∀ c d : ℝ≥0, (P.measures x hx).dh = (c : ℝ≥0∞) • (m x hx).dh →
        (P.measures y hy).dh = (d : ℝ≥0∞) • (m y hy).dh → c = d := by
    intro x y hx hy g hg c d hc hd
    have h1 := hcoh x y hx hy g hg
    rw [hc, hd, Measure.map_smul _ (conj_aemeasurable g _),
      Measure.map_smul _ measurable_subtype_coe.aemeasurable, hmcoh x y hx hy g hg] at h1
    obtain ⟨S, hS0, hSi⟩ := torus_test (P.measures y hy).closed (m y hy).dh
    exact_mod_cast smul_cancel hS0 hSi h1
  have hN : ∀ (N : P.Normalization) x y (hx : Regular G x) (hy : Regular G y) g,
      SendsTorus G x y g → N.b x = N.b y := by
    intro N x y hx hy g hg
    obtain ⟨c, hc0, hc⟩ := hratio x hx
    obtain ⟨d, hd0, hd⟩ := hratio y hy
    rw [hb N x hx c hc0 hc, hb N y hy d hd0 hd, hconj x y hx hy g hg c d hc hd]
  classical
  let b : Space G → ℝ := fun x => if hx : Regular G x then ((hratio x hx).choose : ℝ) else 1
  have hbx : ∀ x (hx : Regular G x), b x = (hratio x hx).choose := fun x hx => by simp [b, hx]
  let N₀ : P.Normalization :=
    { a := a
      b := b
      positive := ha
      ambient := hamb
      toralPositive := fun x hx => by
        rw [hbx x hx]
        exact_mod_cast (hratio x hx).choose_spec.1
      toral := fun x hx => by
        rw [hbx x hx, ENNReal.ofReal_coe_nnreal]
        exact htoral x hx _ (hratio x hx).choose_spec.2 }
  refine ⟨⟨N₀⟩, fun N => ⟨fun M => ⟨?_, fun x hx => ?_⟩, hN N, fun x hx => ?_⟩⟩
  · exact (hau M.a ⟨M.positive, M.ambient⟩).trans (hau N.a ⟨N.positive, N.ambient⟩).symm
  · obtain ⟨c, hc0, hc⟩ := hratio x hx
    rw [hb M x hx c hc0 hc, hb N x hx c hc0 hc]
  · filter_upwards [((hR G hG).2.2 x hx).2] with y hy
    obtain ⟨hy, -, g, hg⟩ := hy
    exact (hN N x y hx hy g hg).symm

end Langlands.Endoscopy.LieKernel
