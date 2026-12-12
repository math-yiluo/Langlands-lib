import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Unitary.CentralQuotientForm

/-! # Formal degrees on the central quotient of the covered general linear group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange MeasureTheory _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] Langlands.trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "E" => σ.Extension
local notation "Z" => Subgroup.center E
local notation "Q" => E ⧸ Z

/-- Every Borel Haar measure on the actual central quotient of the cover is right invariant. -/
theorem kpCentralQuotient_haar_isMulRightInvariant (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace Q := borel Q
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], μ.IsMulRightInvariant := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μ _
  exact Haar.centralQuotient_isMulRightInvariant (kpCover_modularCharacter σ D hn) μ

/-- Schur orthogonality gives a positive formal degree for every irreducible representation
which is square-integrable for the specified Haar measure on the central quotient. -/
theorem exists_kpCentralFormalDegree (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ E V), IsSquareIntegrableModCenter π μ → π.IsIrreducible →
      ∃ d : ℝ, IsCentralFormalDegree μ π d := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.nonarchimedeanGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro μ _ V _ _ π hπ hi
  have := kpCentralQuotient_haar_isMulRightInvariant σ D hn μ
  have := Langlands.isInvInvariant_of_isMulRightInvariant μ
  have hsq := (isSquareIntegrableModCentralSubgroup_center_iff π μ).mpr hπ
  obtain ⟨-, c, -⟩ := hπ
  have hcof := Aubert.General.compactOpenCofinal_of_nonarchimedean E
  refine ⟨HarishChandraSchwartz.formalDegree Z le_rfl μ c.acts hcof hsq hi,
    HarishChandraSchwartz.formalDegree_pos Z le_rfl μ c.acts hcof hsq hi, ?_⟩
  intro v₁ v₂ ℓ₁ ℓ₂
  refine ⟨HarishChandraSchwartz.orthogonalityIntegrand Z c.acts c.acts v₁ ℓ₁.val v₂ ℓ₂.val,
    fun _ => rfl,
    HarishChandraSchwartz.integrable_orthogonalityIntegrand Z le_rfl μ c.acts c.acts
      hsq hsq v₁ ℓ₁ v₂ ℓ₂, ?_⟩
  exact HarishChandraSchwartz.orthogonalityIntegral_eq_formalDegree Z le_rfl μ c.acts hcof hsq hi
    v₁ ℓ₁ v₂ ℓ₂

/-- The formal degree for the specified Haar measure on the actual central quotient. -/
def kpCentralFormalDegree (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ E V), IsSquareIntegrableModCenter π μ → π.IsIrreducible → ℝ :=
  fun μ _ _ _ _ π hπ hi => (exists_kpCentralFormalDegree σ D hn μ π hπ hi).choose

theorem isCentralFormalDegree_kpCentralFormalDegree (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] {V : Type v} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ E V) (hsq : IsSquareIntegrableModCenter π μ) (hi : π.IsIrreducible),
      IsCentralFormalDegree μ π (kpCentralFormalDegree σ D hn μ π hsq hi) :=
  fun μ _ _ _ _ π hsq hi => (exists_kpCentralFormalDegree σ D hn μ π hsq hi).choose_spec

end Langlands.KazhdanPatterson
