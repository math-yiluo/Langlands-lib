import Langlands.Endoscopy.EllipticSL2.CentralizerTopology
import Langlands.Endoscopy.EllipticSL2.Transfer
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Compatible Haar measures on the regular elliptic quotients -/

noncomputable section

open scoped MatrixGroups NNReal
open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology orbitMeasurable
attribute [local instance] orbitBorel torus_isTopologicalGroup torus_t2 torus_compact
  sl2_locallyCompact

variable {F : Type} [NormedField F] [ProperSpace F] {d : F} {z : Torus d}

theorem sl2_secondCountable (F : Type) [NormedField F] [ProperSpace F] :
    SecondCountableTopology (SL(2, F)) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → F))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

attribute [local instance] sl2_secondCountable

theorem sl2_modular_eq_one [CharZero F] (x : SL(2, F)) : modularCharacter x = 1 := by
  let f : SL(2, F) →* ℝ≥0ˣ := MonoidHom.toHomUnits modularCharacter
  have h : x ∈ commutator (SL(2, F)) := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : F)) (by norm_num) (by norm_num)]
    trivial
  exact congrArg Units.val (MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker f h))

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]

theorem sl2_rightInvariant [CharZero F] (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  Langlands.ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one sl2_modular_eq_one μ

variable [Fact (¬ IsSquare d)]

/-- Push the common torus measure to the centralizer of either representative. -/
def centralizerMeasure (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) (dt : Measure (Torus d)) :
    Measure (orbitCentralizer (orbitRep z u i)) :=
  dt.map (centralizerEquiv hz u i)

theorem centralizerMeasure_map (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) (dt : Measure (Torus d)) :
    (centralizerMeasure hz u i dt).map Subtype.val = dt.map (fun w => orbitRep w u i) := by
  unfold centralizerMeasure
  have hm : Measurable (centralizerEquiv hz u i) := (centralizerEquiv hz u i).continuous.measurable
  rw [Measure.map_map measurable_subtype_coe hm]
  exact congrArg (fun f => dt.map f) (funext (centralizerEquiv_apply hz u i))

theorem centralizerMeasure_haar (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool)
    (dt : Measure (Torus d)) [dt.IsHaarMeasure] : (centralizerMeasure hz u i dt).IsHaarMeasure :=
  (centralizerEquiv hz u i).isHaarMeasure_map dt

theorem centralizerMeasure_rightInvariant (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool)
    (dt : Measure (Torus d)) [dt.IsHaarMeasure] :
    (centralizerMeasure hz u i dt).IsMulRightInvariant := by
  have := centralizerMeasure_haar hz u i dt
  constructor
  intro c
  have h : (fun x => x * c) = (fun x => c * x) := by
    funext x
    apply (centralizerEquiv hz u i).symm.injective
    rw [map_mul, map_mul, mul_comm]
  rw [h, map_mul_left_eq_self]

attribute [local instance] centralizerMeasure_haar centralizerMeasure_rightInvariant

theorem exists_compatibleOrbits [CharZero F] (hz : z.val.val.im ≠ 0) (u : Fˣ)
    (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure] :
    ∃ ν : OrbitMeasures z u, CompatibleOrbits μ dt ν := by
  have := sl2_rightInvariant μ
  have he (i : Bool) : CompatibleMeasureExists (orbitCentralizer (orbitRep z u i)) μ
      (centralizerMeasure hz u i dt) := by
    have := isCompact_iff_compactSpace.mp (orbitCentralizer_compact hz u i)
    exact compatibleMeasureExists _ (orbitCentralizer_compact hz u i).isClosed μ _
  unfold CompatibleMeasureExists at he
  choose ν hν using he
  refine ⟨ν, inferInstance, fun i => ⟨centralizerMeasure hz u i dt, inferInstance,
    inferInstance, ?_, centralizerMeasure_map hz u i dt, hν i⟩⟩
  exact ((continuous_subtype_val.comp (centralizerEquiv hz u i).continuous).congr
    (centralizerEquiv_apply hz u i)).measurable

/-- Torus Haar measure with total mass one. -/
def torusProbability (d : F) [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
    [BorelSpace (Torus d)] : Measure (Torus d) :=
  haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

omit [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] in
theorem torusProbability_haar : (torusProbability d).IsHaarMeasure := by
  unfold torusProbability
  infer_instance

omit [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] in
theorem torusProbability_probability : IsProbabilityMeasure (torusProbability d) := by
  exact ⟨haarMeasure_self (K₀ := ⟨⟨(Set.univ : Set (Torus d)), isCompact_univ⟩, by simp⟩)⟩

theorem exists_regularMeasures [CharZero F] (u : Fˣ) (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]
    (dt : Measure (Torus d)) [dt.IsHaarMeasure] :
    ∃ m : RegularMeasures d u, ∀ z hz, CompatibleOrbits μ dt (m z hz) := by
  choose m hm using fun (z : Torus d) (hz : z.val.val.im ≠ 0) => exists_compatibleOrbits hz u μ dt
  exact ⟨m, hm⟩

theorem exists_regularMeasures_probability [CharZero F] (u : Fˣ) :
    ∃ m : RegularMeasures d u, ∀ z hz, CompatibleOrbits haar (torusProbability d) (m z hz) := by
  have := torusProbability_haar (d := d)
  exact exists_regularMeasures u haar (torusProbability d)

end Langlands.Endoscopy.EllipticSL2
