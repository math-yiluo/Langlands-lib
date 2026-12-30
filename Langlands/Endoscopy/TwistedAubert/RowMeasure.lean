import Langlands.Endoscopy.TwistedAubert.RowRadical
import Langlands.Endoscopy.TwistedAubert.RowSupport

/-! # Inversion coordinates for the quotient measure of a whole orbit -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.RowAssignment
open GeneralLinear Geometric NormalizedIntertwining QuotientIntegration
open MeasureTheory MeasureTheory.Measure
open scoped NNReal
universe u
variable {n : ℕ} {B C : BlockShape n} (x : RowAssignment B C)
    (K : Type u) [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] [T2Space K]

local notation "W" => x.cell.val.val
local notation "U" => inversionUnipotent K W
local notation "N" => MonoidHom.ker (parabolicOrbitStagesRetraction K B C W)
local notation "H" => parabolicOrbitNestedIntersection K B C W

/-- Embed the inversions in the actual kernel of the stages retraction. -/
def nestedSection : U →* N :=
  (parabolicOrbitNestedKernelAmbientEquiv K B C W).symm.toMulEquiv.toMonoidHom.comp
    (Subgroup.inclusion x.inversion_le_radical)

omit [IsTopologicalDivisionRing K] [T2Space K] in
theorem nestedSection_val (z : U) : (x.nestedSection K z).val.val.val = z.val := rfl

/-- Multiplication in the nested kernel in intersection and inversion coordinates. -/
def nestedChart : (H × U) ≃ₜ N :=
  (((parabolicOrbitNestedIntersectionAmbientEquiv K B C W).toHomeomorph.prodCongr
    (Homeomorph.refl U)).trans (x.radicalChart K)).trans
      (parabolicOrbitNestedKernelAmbientEquiv K B C W).symm.toHomeomorph

theorem nestedChart_apply (z : H × U) : x.nestedChart K z = z.1.val * x.nestedSection K z.2 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The quotient by the nested intersection is parametrized by the inversions. -/
def quotientChart : U ≃ₜ LeftQuotient H :=
  factorQuotientHomeomorph H (x.nestedSection K) (x.nestedChart K) (x.nestedChart_apply K)

theorem quotientChart_apply (z : U) :
    x.quotientChart K z = Induction.quotientMap H (x.nestedSection K z) := rfl

/-- Match block coordinates of the stable sort with matrix inversions of the cell. -/
def rootEquiv (σ : Equiv.Perm (Fin B.length)) (w : Equiv.Perm (Fin n))
    (hw : w = B.blockPermutation σ⁻¹) : InversionCoordinates B σ ≃ InversionRoot w := by
  subst w
  exact Unnormalized.inversionCoordinatesEquiv B σ

/-- The point of the nested kernel determined by the standard block coordinates. -/
def kernelPoint (z : InversionCoordinates B x.order → K) : N :=
  x.nestedSection K ((inversionCoordinates W).symm
    (fun r => z ((rootEquiv x.order W x.cell_permutation).symm r)))

def quotientPoint (z : InversionCoordinates B x.order → K) : LeftQuotient H :=
  Induction.quotientMap H (x.kernelPoint K z)

theorem continuous_quotientPoint : Continuous (x.quotientPoint K) := by
  have hc : Continuous (fun z : InversionCoordinates B x.order → K =>
      fun r => z ((rootEquiv x.order W x.cell_permutation).symm r)) :=
    continuous_pi fun _ => continuous_apply _
  exact (x.quotientChart K).continuous.comp ((inversionCoordinates W).symm.continuous.comp hc)

section
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)

private theorem root_value (σ : Equiv.Perm (Fin B.length)) (w : Equiv.Perm (Fin n))
    (hw : w = B.blockPermutation σ⁻¹) (z : InversionCoordinates B σ → F.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ((inversionCoordinates w).symm (fun r => z ((rootEquiv σ w hw).symm r))).val =
      inversionRadical B σ z := by
  subst w
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let e := Unnormalized.inversionCoordinatesEquiv B σ
  have h := Unnormalized.inversionRadical_eq F B σ (fun r => z (e.symm r))
  simp only [e,Equiv.symm_apply_apply] at h
  refine Eq.trans ?_ h.symm
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [inversionCoordinates_symm_entry]
  let := F.canonicalTopologicalData.topology
  let := isTopologicalRing F.canonicalTopologicalData
  rw [inversionCoordinates_symm_entry]
  rfl

theorem kernelPoint_val (z : InversionCoordinates B x.order → F.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    (x.kernelPoint F.Carrier z).val.val.val = inversionRadical B x.order z :=
  root_value F T x.order W x.cell_permutation z

end

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]

set_option maxHeartbeats 900000 in
/-- The same nonzero factor works for every section and every evaluation point. -/
theorem quotient_eq (m : ParabolicOrbitIntegralMeasures K B C W)
    (μ : Measure K) [μ.IsAddHaarMeasure] :
    letI : MeasurableSpace (LeftQuotient H) := borel _
    ∃ c : ℝ≥0, c ≠ 0 ∧ m.quotient = c • Measure.map (x.quotientPoint K)
      (Measure.pi fun _ => μ) := by
  let _ : MeasurableSpace N := borel _
  have _ : BorelSpace N := ⟨rfl⟩
  let _ : MeasurableSpace H := borel _
  have _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient H) := borel _
  have _ : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let _ : MeasurableSpace U := borel _
  have _ : BorelSpace U := ⟨rfl⟩
  have _ : LocallyCompactSpace U := (inversionCoordinates W).isOpenEmbedding.locallyCompactSpace
  have _ : SecondCountableTopology U := (inversionCoordinates W).isEmbedding.secondCountableTopology
  have _ := m.intersectionRight
  let ν : Measure U := Measure.map (inversionCoordinates W).symm (Measure.pi fun _ => μ)
  have _ : IsMulRightInvariant ν := isMulRightInvariant_map_inversionCoordinates_symm μ W
  have _ : IsFiniteMeasureOnCompacts ν := IsFiniteMeasureOnCompacts.map _ _
  have _ : ν.IsOpenPosMeasure := (inversionCoordinates W).symm.continuous.isOpenPosMeasure_map
    (inversionCoordinates W).symm.surjective
  obtain ⟨c,hc,hm⟩ := m.compatible.exists_eq_smul_map_factorQuotientHomeomorph
    (x.nestedSection K) (x.nestedChart K) (x.nestedChart_apply K) ν
  refine ⟨c,hc,hm.trans ?_⟩
  let e := rootEquiv x.order W x.cell_permutation
  let Ψ := MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl K)
  have hΨ : MeasurePreserving Ψ (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e
      (MeasurableEquiv.refl K) (fun _ => MeasurePreserving.id μ)
  have hpt : x.quotientPoint K = x.quotientChart K ∘ (inversionCoordinates W).symm ∘ Ψ := rfl
  rw [hpt, ← Measure.map_map (x.quotientChart K).continuous.measurable
      ((inversionCoordinates W).symm.continuous.measurable.comp Ψ.measurable),
    ← Measure.map_map (inversionCoordinates W).symm.continuous.measurable Ψ.measurable, hΨ.map_eq]
  rfl

end Langlands.Endoscopy.TwistedAubert.RowAssignment
