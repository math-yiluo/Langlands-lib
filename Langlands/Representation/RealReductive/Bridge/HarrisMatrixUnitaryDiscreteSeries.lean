import Langlands.Representation.RealReductive.Tempered
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket
import Langlands.Shimura.Unitary.HarrisUnitaryCompactComparison

/-!
# Harris matrix realizations as representations of the real reductive group `U(n - 1, 1)`

The Harris matrix realizations `HarrisMatrixRealRepresentation n Unit ()` act on the group
`HarrisUnitaryGroup n Unit ()`, which is the carrier `(ClozelRealPlace.noncompactInvolution n).unitary`
of the linear real reductive group `clozelNoncompactUnitary n` (`U(n - 1, 1)`). This module
identifies the two descriptions of the compact subgroup, of the compact-finite vectors and of
`⁰G`, and shows that the matrix discrete-series test `IsHarrisMatrixDiscreteSeries` is the
discrete-series predicate `IsDiscreteSeries` of the real reductive group, for a measure and its
image on `⁰G`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal

universe h

variable (n : ℕ)

/-- The compact subgroup `harrisUnitaryCompact n Unit ()` of the Harris matrix realizations is
the maximal compact subgroup of `U(n - 1, 1)`. -/
theorem harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact :
    harrisUnitaryCompact n Unit () = (clozelNoncompactUnitary n).maximalCompact := by
  rw [clozelNoncompactUnitary_maximalCompact, harrisUnitaryCompact_eq]

/-- `⁰G` is the whole group `U(n - 1, 1)`. -/
theorem clozelNoncompactUnitary_zeroGroup_eq_top :
    (clozelNoncompactUnitary n).zeroGroup = ⊤ :=
  (generalLinearStructure n).2.2.2

theorem mem_clozelNoncompactUnitary_zeroGroup
    (g : (ClozelRealPlace.noncompactInvolution n).unitary) :
    g ∈ (clozelNoncompactUnitary n).zeroGroup := by
  rw [clozelNoncompactUnitary_zeroGroup_eq_top]
  exact Subgroup.mem_top g

/-- The identification of `U(n - 1, 1)` with its subgroup `⁰G`. -/
def clozelNoncompactUnitaryZeroGroupEquiv :
    (ClozelRealPlace.noncompactInvolution n).unitary ≃ₜ* (clozelNoncompactUnitary n).zeroGroup where
  toFun g := ⟨g, mem_clozelNoncompactUnitary_zeroGroup n g⟩
  invFun g := g
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

@[simp]
theorem coe_clozelNoncompactUnitaryZeroGroupEquiv
    (g : (ClozelRealPlace.noncompactInvolution n).unitary) :
    ((clozelNoncompactUnitaryZeroGroupEquiv n g : (clozelNoncompactUnitary n).zeroGroup) :
      (ClozelRealPlace.noncompactInvolution n).unitary) = g :=
  rfl

variable {n}

/-- The Hilbert representation of `U(n - 1, 1)` carried by a Harris matrix realization. -/
def harrisMatrixHilbertRepresentation
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    HilbertRepresentation.{0, h} (ClozelRealPlace.noncompactInvolution n).unitary where
  Space := T.Space
  action := T.action
  continuous_action := T.continuous_action

@[simp]
theorem harrisMatrixHilbertRepresentation_action
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (harrisMatrixHilbertRepresentation T).action = T.action :=
  rfl

/-- The Hilbert representation of a Harris matrix realization is irreducible. -/
theorem harrisMatrixHilbertRepresentation_isIrreducible
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ()) :
    (harrisMatrixHilbertRepresentation T).IsIrreducible :=
  T.irreducible

/-- The `K`-finite vectors of `U(n - 1, 1)` acting through a bounded representation are the
finite vectors of its matrix compact action. -/
theorem mem_kFiniteVectors_clozelNoncompactUnitary_iff {V : Type h} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : (ClozelRealPlace.noncompactInvolution n).unitary →* (V →L[ℂ] V))
    (v : V) :
    v ∈ Langlands.Archimedean.kFiniteVectors (Langlands.Archimedean.linearRepresentation π)
        (clozelNoncompactUnitary n).maximalCompact ↔
      v ∈ (FiniteVectors.subrepresentation (harrisMatrixCompactAction n Unit () π)).toSubmodule := by
  rw [← harrisUnitaryCompact_eq_clozelNoncompactUnitary_maximalCompact]
  rfl

/-- The matrix discrete-series test of a Harris matrix realization for a measure `μ` is the
discrete-series predicate of `U(n - 1, 1)` for the image of `μ` on `⁰G`. -/
theorem isHarrisMatrixDiscreteSeries_iff_isDiscreteSeries
    (T : HarrisMatrixRealRepresentation.{0, h} n Unit ())
    (μ : Measure (ClozelRealPlace.noncompactInvolution n).unitary) :
    IsHarrisMatrixDiscreteSeries n Unit () T.action μ ↔
      IsDiscreteSeries (clozelNoncompactUnitary n) (harrisMatrixHilbertRepresentation T)
        (μ.map (clozelNoncompactUnitaryZeroGroupEquiv n)) := by
  have hmem : ∀ f : (clozelNoncompactUnitary n).zeroGroup → ℂ, Continuous f →
      (MemLp f 2 (μ.map (clozelNoncompactUnitaryZeroGroupEquiv n)) ↔
        MemLp (f ∘ clozelNoncompactUnitaryZeroGroupEquiv n) 2 μ) := fun f hf =>
    memLp_map_measure_iff hf.aestronglyMeasurable
      (clozelNoncompactUnitaryZeroGroupEquiv n).continuous.measurable.aemeasurable
  constructor
  · rintro ⟨hU, hL⟩
    refine ⟨fun g x y => hU g x y, fun v hv w hw => ?_⟩
    rw [hmem _ (continuous_coefficient (clozelNoncompactUnitary n) _ v w)]
    exact hL ⟨v, (mem_kFiniteVectors_clozelNoncompactUnitary_iff _ v).mp hv⟩
      ⟨w, (mem_kFiniteVectors_clozelNoncompactUnitary_iff _ w).mp hw⟩
  · rintro ⟨hU, hL⟩
    refine ⟨fun g x y => hU (clozelNoncompactUnitaryZeroGroupEquiv n g) x y, fun x y => ?_⟩
    have h := hL (x : T.Space) ((mem_kFiniteVectors_clozelNoncompactUnitary_iff _ _).mpr x.2)
      (y : T.Space) ((mem_kFiniteVectors_clozelNoncompactUnitary_iff _ _).mpr y.2)
    exact (hmem _ (continuous_coefficient (clozelNoncompactUnitary n)
      (harrisMatrixHilbertRepresentation T) _ _)).mp h

/-- The image on `⁰G` of a Haar measure on `U(n - 1, 1)` is a Haar measure. -/
theorem isHaarMeasure_map_clozelNoncompactUnitaryZeroGroupEquiv
    (μ : Measure (ClozelRealPlace.noncompactInvolution n).unitary) [μ.IsHaarMeasure] :
    (μ.map (clozelNoncompactUnitaryZeroGroupEquiv n)).IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map μ _

end Langlands.RealReductive
