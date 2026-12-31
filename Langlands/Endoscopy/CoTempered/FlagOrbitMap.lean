import Langlands.Endoscopy.CoTempered.FlagVolume
import Langlands.Representation.Plancherel.StandardIntertwiningGroupTransport

/-! # Transport of compact orbit normalization on two unipotent radicals -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration

universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (K : OpenSubgroup G)
  {A B A' B' : Subgroup G}
  (e : G ≃ₜ* G) (hK' : ∀ y, y ∈ K ↔ e y ∈ K)
  (hU : ∀ y, y ∈ A ↔ e y ∈ A') (hV : ∀ y, y ∈ B ↔ e y ∈ B')
  (hB : IsClosed (B : Set G)) (hB' : IsClosed (B' : Set G))

local notation "q" => ambientEquivQuotient e hU hV
local notation "t" => GroupTransport.subgroupEquiv e hV
local notation "J₁" => compactOpenPreimage K B.subtype hB.isClosedEmbedding_subtypeVal
local notation "J₂" => compactOpenPreimage K B'.subtype hB'.isClosedEmbedding_subtypeVal
local notation "O₁" => compactOpenQuotientOrbit (A.subgroupOf B) J₁
local notation "O₂" => compactOpenQuotientOrbit (A'.subgroupOf B') J₂

include hK' in
omit [IsTopologicalGroup G] in
theorem orbit_preimage : (q) ⁻¹' (O₂) = O₁ := by
  ext z
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨(t).symm y, (hK' _).mpr ?_, (q).injective ?_⟩
    · change ((t) ((t).symm y) : B') ∈ (J₂)
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact hy
    · change (q) (Quotient.mk _ ((t).symm y)) = _
      rw [ambientEquivQuotient_mk, ContinuousMulEquiv.apply_symm_apply]
      exact he
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(t) y, (hK' _).mp hy, rfl⟩

variable [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (QuotientSpace (U := A) B)] [BorelSpace (QuotientSpace (U := A) B)]
  [MeasurableSpace (QuotientSpace (U := A') B')] [BorelSpace (QuotientSpace (U := A') B')]
  (hK : IsCompact (K : Set G)) (hA : IsClosed (A : Set G)) (hA' : IsClosed (A' : Set G))
  (coverA : ∀ a : A, ∃ C : OpenSubgroup A, IsCompact (C : Set A) ∧ a ∈ C)
  (coverB : ∀ b : B, ∃ C : OpenSubgroup B, IsCompact (C : Set B) ∧ b ∈ C)
  (coverA' : ∀ a : A', ∃ C : OpenSubgroup A', IsCompact (C : Set A') ∧ a ∈ C)
  (coverB' : ∀ b : B', ∃ C : OpenSubgroup B', IsCompact (C : Set B') ∧ b ∈ C)
  (c : ℝ≥0)

local notation "μ₁" => flagVolume K hK A B hA hB coverA coverB c
local notation "μ₂" => flagVolume K hK A' B' hA' hB' coverA' coverB' c

include hK' in
/-- The compact orbit fixes the scale after transport by an automorphism preserving `K`. -/
theorem map_flagVolume : (μ₁).map (q) = μ₂ := by
  by_cases hc : c = 0
  · simp [hc, flagVolume]
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK A B hA hB coverA
  have h := flagVolume_compatible K hK A B hA hB coverA coverB c hc
  let : (μ₁).Regular := h.regular
  let : ((μ₁).map (q)).Regular := Measure.Regular.map (q)
  have mass : (μ₁).map (q) (O₂) = c := by
    rw [Measure.map_apply (q).measurable (isOpen_compactOpenQuotientOrbit _ _).measurableSet,
      orbit_preimage K e hK' hU hV hB hB']
    exact flagVolume_orbit K hK A B hA hB coverA coverB c
  refine eq_flagVolume K hK A' B' hA' hB' coverA' coverB' c _ ?_
    (ambientEquivQuotient_map_right_invariant e hU hV (μ₁) h.right_invariant) mass
  intro hz
  rw [hz] at mass
  exact ENNReal.coe_ne_zero.mpr hc mass.symm

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
