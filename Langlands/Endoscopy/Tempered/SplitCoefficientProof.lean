import Langlands.Endoscopy.Tempered.SplitCoefficientStatement
import Langlands.Endoscopy.Tempered.SplitFiltrationProof
import Langlands.Endoscopy.Tempered.SplitOrbitPatchProof
import Langlands.Endoscopy.Tempered.SplitOrbitOpenProof
import Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof

/-! # Extraction of the pinned coefficient from split nilpotent orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MeasureTheory.Measure MulAction Tempered HarmonicAnalysis QuotientIntegration
  ActionOrbital HarmonicAnalysis.UnitConjugation

universe i v o k

namespace Coefficient

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {b : Family} {n : ℕ} {X : lieSpace b n F}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem principal_pow_eq_zero_iff (c : Fin n → F) (hc : ∀ i, c i ≠ 0)
    (hX : X.val = ∑ i : Fin n, c i • negativeSimple b F i) :
    ∀ j : ℕ, X.val ^ j = 0 ↔ size b n ≤ j := by
  rw [hX]
  exact (splitCentralizer F b n c hc).2.1

private theorem notMem_support (hx : ∀ j : ℕ, X.val ^ j = 0 ↔ size b n ≤ j)
    {D : Distribution (lieSpace b n F)} (h : OtherNilpotent X D) : X ∉ D.support := by
  obtain ⟨Z, hz, hd, _, ν, hD⟩ := h
  exact (splitOrbitOpen F b n X hx).2 Z hz hd ν D hD

private theorem otherRegular_properties [IsModuleTopology F (lieSpace b n F)]
    [MeasurableSpace (points b n F)] [BorelSpace (points b n F)]
    {μ : Measure (points b n F)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {D : Distribution (lieSpace b n F)} (h : OtherRegular X μ D) :
    SquareHomogeneous F D (2 * n ^ 2) ∧ OtherNilpotent X D := by
  obtain ⟨c, Z, hc, hz, hd, _, _, _, mν, _, dh, _, _, ν, hν, hD⟩ := h
  exact ⟨splitOrbitScaling F b n c hc Z hz μ dh ν hν D hD,
    Z, ⟨size b n, (principal_pow_eq_zero_iff c hc hz _).mpr le_rfl⟩, hd, mν, ν, hD⟩

end Coefficient

open Coefficient in
set_option maxHeartbeats 1400000 in
/-- Normalize the measures before choosing a character family. For the stated
orbital integrals all regular terms are square homogeneous, and the ordinary
germ and multiplicity hypotheses identify the pinned coefficient. -/
theorem splitCoefficient : SplitCoefficientStatement.{i,v,o,k} := by
  intro F _ _ _ _ _ b n ψ _ G Y β U χ
  let _ := adjointAction b n F
  obtain ⟨e, X, c, d, L, t, hs, hn, h₀, h₁, he, hc, hX, hpin, hd, hlo, hlc,
    hmatch, ht, hlat⟩ := splitFiltration F b n ψ
  have hx := principal_pow_eq_zero_iff c hc hX
  refine ⟨e, X, hs, hn, h₀, h₁, he, hpin, hx, PrincipalPatch.dimension F b n, ?_⟩
  intro H _ _ _ _ _ _ _ _ _ _ _ μ _ _ dY
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let B := hB.annihilator (L : Set Y)
  obtain ⟨_, a, ha, hμ, hright, dh, hh, hr, ν, hν, hsmall, hp⟩ :=
    splitOrbitPatch F b n c hc X hX μ dY e L B d h₀ h₁ he hlo hlc
      (hB.isOpen_annihilator hlc) (hB.isCompact_annihilator_compactOpen L hlo hlc) hd hmatch
  refine ⟨a, ha, hμ, hright, dh, hh, hr, ν, hν, ?_⟩
  intro I π O _ D r₀ hdim hD hother hlower
  obtain ⟨hsq, hpatch⟩ := (hp t ht).2 (D.regular r₀) hD
  have hrest (r : O) (h : r ≠ r₀) := otherRegular_properties (hother r h)
  have hreg : ∀ r, SquareHomogeneous F (D.regular r) D.dim := by
    intro r
    rw [hdim]
    by_cases h : r = r₀
    · exact h.symm ▸ hsq
    · exact (hrest r h).1
  refine ⟨hreg, ?_⟩
  intro hgerm hlow hmult
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  have : (a • μ).Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine ordinaryCoefficient ψ hs hn dY (a • μ) π D e r₀ X U χ h₀ h₁ hgerm hreg hlow
    (fun r h => notMem_support hx (hrest r h).2) (fun j => notMem_support hx (hlower j)) ?_ hmult
  apply hlat
  · obtain ⟨V, hv, _, hv'⟩ := hsmall
    exact ⟨V, hv, fun W hw ho hk => (hv' W hw ho hk).2⟩
  · rw [hdim]
    exact hpatch

end Langlands.Endoscopy.SplitBC
