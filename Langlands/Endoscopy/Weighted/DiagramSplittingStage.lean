import Langlands.Endoscopy.Cover.CommonSplittingFieldProof
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # A simultaneous splitting stage for diagram tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry GroupScheme Cover.CommonSplittingField

universe u v
variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
  {ι : Type v} (E : FiniteGaloisIntermediateField F Ω)
  (T : ι → CommGroupScheme (Spec (CommRingCat.of F)))

/-- One finite Galois extension in the chosen closure, containing the auxiliary
field and splitting every torus used in the diagram. -/
structure DiagramSplittingStage where
  field : FiniteGaloisIntermediateField F Ω
  contains : E ≤ field
  split : ∀ i, IsSplitTorus ((CommGroupScheme.baseChange
    (algebraBaseMap F field)).obj (T i)).toGrp

namespace DiagramSplittingStage

/-- The auxiliary field may already contain the fields used for the integral
models. No unramifiedness is required of the resulting compositum. -/
theorem exists_stage [IsSepClosure F Ω] [Finite ι] (h : ∀ i, IsTorus (T i).toGrp) :
    Nonempty (DiagramSplittingStage E T) := by
  classical
  let := Fintype.ofFinite ι
  have hs (i : ι) : ∃ L : FiniteGaloisIntermediateField F Ω,
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj (T i)).toGrp := by
    obtain ⟨L, _, _, hL⟩ := exists_intermediateField (K := Ω) (T i) (h i)
    exact ⟨⟨L⟩, hL⟩
  choose L hL using hs
  refine ⟨⟨E ⊔ Finset.univ.sup L, le_sup_left, fun i => ?_⟩⟩
  have hi : L i ≤ E ⊔ Finset.univ.sup L :=
    (Finset.le_sup (f := L) (Finset.mem_univ i)).trans le_sup_right
  exact isSplitTorus_of_algHom (T i) (hL i) (IntermediateField.inclusion hi)

variable {E T} (D : DiagramSplittingStage E T)

/-- This also works after adjoining the coefficients of geometric Lie vectors. -/
theorem split_of_le {L : IntermediateField F Ω} (h : D.field.toIntermediateField ≤ L) (i : ι) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj (T i)).toGrp :=
  isSplitTorus_of_algHom (T i) (D.split i) (IntermediateField.inclusion h)

/-- Combine the splitting stage with a further finite field of definition. -/
def enlarge (L : FiniteGaloisIntermediateField F Ω) : DiagramSplittingStage (E ⊔ L) T where
  field := D.field ⊔ L
  contains := sup_le_sup_right D.contains L
  split := D.split_of_le (L := (D.field ⊔ L).toIntermediateField) le_sup_left

end DiagramSplittingStage
end Langlands.Endoscopy.Weighted
