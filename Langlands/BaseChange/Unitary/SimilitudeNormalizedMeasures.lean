import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.BaseChange.CompactCentralizerNormalization
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalMeasures

/-! # Orbital measures at all points, normalized on torus centralizers -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.ModularCharacter Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X Y : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y]

open Classical in
/-- Use the largest compact open subgroup for normalization when one exists. -/
def similitudeCentralizerHaar (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] : Measure X :=
  if h : HasLargestCompactOpenSubgroup X then h.haar else Measure.haar

instance : (similitudeCentralizerHaar X).IsHaarMeasure := by
  unfold similitudeCentralizerHaar
  split <;> infer_instance

/-- The centralizer measure gives mass one to the largest compact open subgroup
whenever this subgroup exists. -/
def SimilitudeLocalOrbitalMeasures.Normalized {θ : X →* X} {μ : Measure X}
    (m : SimilitudeLocalOrbitalMeasures θ μ) : Prop :=
  ∀ x : X, ∀ h : HasLargestCompactOpenSubgroup (twistedCentralizer θ x), m.centralizer x = h.haar

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
/-- The normalization is compatible with every topological centralizer equivalence
whose source has a largest compact open subgroup. -/
theorem SimilitudeLocalOrbitalMeasures.Normalized.map_centralizer
    {θ : X →* X} {η : Y →* Y} {μ : Measure X} {ν : Measure Y}
    {m : SimilitudeLocalOrbitalMeasures θ μ} {m' : SimilitudeLocalOrbitalMeasures η ν}
    (hm : m.Normalized) (hm' : m'.Normalized) (hη : Continuous η) {x : X} {y : Y}
    (e : twistedCentralizer θ x ≃ₜ* twistedCentralizer η y)
    (h : HasLargestCompactOpenSubgroup (twistedCentralizer θ x)) :
    Measure.map e (m.centralizer x) = m'.centralizer y := by
  have k := h.of_isClosedEmbedding e.symm.toMonoidHom e.symm.toHomeomorph.isClosedEmbedding
  let : SecondCountableTopology (twistedCentralizer η y) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace (twistedCentralizer η y) :=
    (isClosed_twistedCentralizer η hη y).locallyCompactSpace
  rw [hm x h, hm' y k]
  exact h.map_haar k e

/-- Trivial modular characters on the group and on all twisted centralizers
suffice for quotient measures, with a prescribed normalization at each point. -/
theorem exists_normalized_similitudeLocalOrbitalMeasures (θ : X →* X) (hθ : Continuous θ)
    (hX : ∀ x : X, modularCharacter x = 1)
    (hC : ∀ x : X,
      letI : LocallyCompactSpace (twistedCentralizer θ x) :=
        (isClosed_twistedCentralizer θ hθ x).locallyCompactSpace
      ∀ a : twistedCentralizer θ x, modularCharacter a = 1) :
    ∃ m : SimilitudeLocalOrbitalMeasures θ (Measure.haar : Measure X),
      m.Normalized := by
  let μ : Measure X := Measure.haar
  let : μ.IsMulRightInvariant := isMulRightInvariant_of_modularCharacter_eq_one hX μ
  let _ (x : X) : LocallyCompactSpace (twistedCentralizer θ x) :=
    (isClosed_twistedCentralizer θ hθ x).locallyCompactSpace
  let _ (x : X) : SecondCountableTopology (twistedCentralizer θ x) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  let ν (x : X) := similitudeCentralizerHaar (twistedCentralizer θ x)
  have hν (x : X) : (ν x).IsMulRightInvariant :=
    isMulRightInvariant_of_modularCharacter_eq_one (hC x) (ν x)
  obtain ⟨o, ho⟩ := exists_regularOrbitalMeasures_of_centralizer θ μ (X := Set.univ)
    (fun x => ν x.val) (fun x => isClosed_twistedCentralizer θ hθ x.val)
    (fun _ => inferInstance) (fun x => hν x.val)
  refine ⟨{ haar := inferInstance
            rightInvariant := ‹μ.IsMulRightInvariant›
            centralizer := fun x => o.centralizer ⟨x, Set.mem_univ _⟩
            centralizerHaar := fun x => o.haar ⟨x, Set.mem_univ _⟩
            centralizerRightInvariant := fun x => o.rightInvariant ⟨x, Set.mem_univ _⟩
            quotient := fun x => o.quotient ⟨x, Set.mem_univ _⟩
            compatible := fun x => o.compatible ⟨x, Set.mem_univ _⟩ }, ?_⟩
  intro x hx
  refine (congrFun ho ⟨x, Set.mem_univ _⟩).trans ?_
  change similitudeCentralizerHaar (twistedCentralizer θ x) = hx.haar
  rw [similitudeCentralizerHaar, dite_eq_left hx]

end Langlands.BaseChange.Unitary
