import Langlands.Analysis.Local.NormalSubgroupModularCharacter
import Langlands.Analysis.Local.OpenHomQuotientFibration
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Group.OpenHomLeftQuotient

/-! # Weil normalization of the kernel of an open homomorphism -/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal

/-- Haar measure on a closed normal subgroup of a unimodular group is
right invariant. -/
theorem isMulRightInvariant_closedNormalSubgroup
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] : μH.IsMulRightInvariant := by
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  let : BorelSpace (G ⧸ H) := ⟨rfl⟩
  constructor
  intro h
  have hg : modularCharacter (h : G) = 1 := by
    change modularCharacterFun (h : G) = 1
    rw [modularCharacterFun_eq_haarScalarFactor μG]
    simp only [map_mul_right_eq_self, haarScalarFactor_self]
  have hh : modularCharacter h = 1 :=
    (modularCharacter_normalSubgroup H hH h).trans hg
  rw [map_right_mul_eq_modularCharacterFun_smul]
  change modularCharacter h • μH = μH
  rw [hh, one_smul]

/-- The quotient by the kernel of a continuous open surjection is
homeomorphic to its target. -/
def leftQuotientKerHomeomorphOfOpenSurjection
    {G D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (q : G →* D)
    (hq : Continuous q) (hopen : IsOpenMap q) (hs : Surjective q) :
    LeftQuotient q.ker ≃ₜ D := by
  have hcover (d : D) : ∃ g : G, d * (q g)⁻¹ ∈ (⊥ : Subgroup D) := by
    obtain ⟨g, rfl⟩ := hs d
    exact ⟨g, by simp⟩
  exact (leftQuotientHomeomorphOfOpenHom q q.ker ⊥ rfl hq hopen hcover).trans
    trivialQuotientHomeomorph

section Normalization

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (q : G →* D) [MeasurableSpace q.ker] [BorelSpace q.ker]
  [MeasurableSpace (LeftQuotient q.ker)] [BorelSpace (LeftQuotient q.ker)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  (μD : Measure D) [μD.IsHaarMeasure]

/-- A continuous open surjection to an abelian group admits a kernel Haar
normalization whose compatible quotient measure pushes forward to a prescribed
target Haar measure. -/
theorem exists_isCompatible_ker_map_eq
    (hq : Continuous q) (hopen : IsOpenMap q) (hs : Surjective q) :
    ∃ (μK : Measure q.ker) (_ : μK.IsHaarMeasure) (_ : μK.IsMulRightInvariant)
      (νK : Measure (LeftQuotient q.ker)),
      IsCompatible q.ker μG μK νK ∧
        νK.map (leftQuotientDescendHom q q.ker le_rfl) = μD := by
  have hK : IsClosed (q.ker : Set G) := isClosed_singleton.preimage hq
  let : LocallyCompactSpace q.ker := hK.locallyCompactSpace
  let : SecondCountableTopology q.ker :=
    TopologicalSpace.Subtype.secondCountableTopology (q.ker : Set G)
  let η : Measure q.ker := Measure.haar
  have : η.IsMulRightInvariant :=
    isMulRightInvariant_closedNormalSubgroup q.ker hK μG η
  obtain ⟨ν, hν⟩ := compatibleMeasureExists q.ker hK μG η
  let e := leftQuotientKerHomeomorphOfOpenSurjection q hq hopen hs
  have he : (e : LeftQuotient q.ker → D) = leftQuotientDescendHom q q.ker le_rfl := by
    funext y
    induction y using Quotient.inductionOn with
    | h g => rfl
  let νD : Measure D := ν.map e
  have : ν.Regular := hν.regular
  have : νD.Regular := Measure.Regular.map e
  have hem : Measurable (e : LeftQuotient q.ker → D) := e.continuous.measurable
  have hright (d : D) : νD.map (· * d) = νD := by
    obtain ⟨g, rfl⟩ := hs d
    have hcomp : (· * q g) ∘ e = e ∘ rightTranslate q.ker g := by
      funext y
      induction y using Quotient.inductionOn with
      | h x => exact (map_mul q x g).symm
    change (ν.map e).map (· * q g) = ν.map e
    rw [Measure.map_map (measurable_mul_const _) hem, hcomp,
      ← Measure.map_map hem (rightTranslate q.ker g).continuous.measurable,
      (hν.right_invariant g).map_eq]
  have : νD.IsMulLeftInvariant := ⟨fun d => by
    simpa only [mul_comm d] using hright d⟩
  have : NeZero νD := ⟨fun hzero => hν.nonzero (Measure.measure_univ_eq_zero.mp (by
    simpa [νD, Measure.map_apply hem MeasurableSet.univ] using
      congrArg (fun m : Measure D => m Set.univ) hzero))⟩
  have : νD.IsHaarMeasure := {}
  let c := haarScalarFactor νD μD
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure νD μD).ne'
  let μK : Measure q.ker := c • η
  have : μK.IsHaarMeasure := IsHaarMeasure.nnreal_smul η hc
  have : μK.IsMulRightInvariant := inferInstanceAs (c • η).IsMulRightInvariant
  obtain ⟨νK, hνK⟩ := compatibleMeasureExists q.ker hK μG μK
  refine ⟨μK, ‹μK.IsHaarMeasure›, ‹μK.IsMulRightInvariant›, νK, hνK, ?_⟩
  have hscale : c • νK = ν := by
    simpa only [one_smul] using hν.smul_eq_smul hK hνK
      (a := 1) (b := c) (one_smul ℝ≥0 μG).symm rfl
  have hmap := congrArg (Measure.map e) hscale
  change (c • νK).map e = νD at hmap
  rw [Measure.map_smul c hem.aemeasurable, show νD = c • μD from isMulLeftInvariant_eq_smul νD μD]
    at hmap
  rw [← he]
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    congrArg (fun m : Measure D => c⁻¹ • m) hmap

end Normalization

end Langlands.QuotientIntegration
