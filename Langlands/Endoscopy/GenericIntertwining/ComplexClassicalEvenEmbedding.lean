import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalEvenEmbeddingStatement
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalEvenBorelTorus
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexCuspidal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpecialConnected
import Langlands.Endoscopy.GenericIntertwining.ComplexTorusPresentation
import Langlands.Representation.RealReductive.ConnectedInnerType

/-! # Isometric tempered embedding for complex even special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)

universe w

variable (m : ℕ)

private theorem evenBorel_split_real (X : (evenBorel m).pair.splitPart)
    (i : Index .sp (m + 1)) : ((X : Mat .sp (m + 1) ℂ) i i).im = 0 := by
  have h := (evenBorel m).pair.dagger_eq X X.2
  exact Complex.conj_eq_iff_im.mp (congrArg (fun A : Mat .sp (m + 1) ℂ => A i i) h)

private theorem evenBorelTorus_row (t : Fin (m + 1) → ℂˣ) (i : Fin (m + 1)) :
    ((specialComplex m).toUnits (evenBorelTorus m t)).val (row .sp i) (row .sp i) = (t i : ℂ) := by
  change Matrix.diagonal (fun x => (weight .sp x t : ℂ)) (row .sp i) (row .sp i) = _
  rw [Matrix.diagonal_apply_eq, weight_row_eq]

private theorem evenInducing_of_row (d : Fin (m + 1) → ComplexCharacterData)
    (g : (evenBorel m).pair.zeroLeviSubgroup) (t : Fin (m + 1) → ℂˣ)
    (ht : ∀ i, ((specialComplex m).toUnits g).val (row .sp i) (row .sp i) = (t i : ℂ)) :
    evenInducing m (dataCharacter d) g = ∏ i, (d i).character (t i) := by
  rw [evenInducing_apply]
  exact Finset.prod_congr rfl fun i _ => congrArg (d i).character (Units.ext (ht i))

/-- The character embedding for the minimal pair is the explicit even principal series. -/
theorem evenTemperedEmbedding : EvenTemperedEmbeddingStatement.{w} m := by
  intro _ _ μ _ π hirr hu htemp
  let _ := evenSO_connectedSpace m
  have hR := (specialComplex m).isInnerType_of_connectedSpace
  have hl := borelLabel_injective (size .sp (m + 1))
  have hab (x y : (evenBorel m).pair.zeroLeviSubgroup) : x * y = y * x :=
    Subtype.ext (congrArg (fun z : (evenBorel m).pair.leviSubgroup => z.val)
      ((evenBorel m).levi_commute hl ⟨x, x.2.1⟩ ⟨y, y.2.1⟩).eq)
  obtain ⟨χ, hχ, ν, hunit, him, e, he⟩ := temperedCharacterEmbedding (evenBorel m).pair
    ((evenBorel m).minimal_of_injective hl) hR (even_isMinimal_of_isCuspidal m) hab μ π hirr hu htemp
  obtain ⟨d, hd, hδ, hν⟩ := exists_unitary_flag_data (evenBorel m) hl (evenBorel_split_real m)
    (row .sp) (evenBorelTorus m) (continuous_evenBorelTorus m)
    (fun g => ⟨_, evenBorelTorus_entry m g⟩) (evenBorelTorus_row m)
    (fun d => evenInducing m (dataCharacter d)) (evenInducing_of_row m) χ hχ ν hunit him
  subst χ ν
  exact ⟨d, hd, e, he⟩

/-- The closed invariant image fills an irreducible principal series. -/
theorem evenTemperedPresentation_of_irreducible (hi : EvenPrincipalSeriesIrreducibleStatement m) :
    EvenTemperedPresentationStatement.{w} m := by
  intro _ _ μ _ π hirr hu htemp
  obtain ⟨d, hd, e, he⟩ := evenTemperedEmbedding m μ π hirr hu htemp
  exact ⟨d, hd, LinearIsometryEquiv.ofSurjective e
    (HilbertRepresentation.surjective_of_isometry_intertwines (σ := π) hirr.1 (hi d hd) e he), he⟩

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
