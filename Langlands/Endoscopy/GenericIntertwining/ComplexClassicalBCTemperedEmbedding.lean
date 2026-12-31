import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalBCTemperedEmbeddingStatement
import Langlands.Endoscopy.GenericIntertwining.ComplexTorusPresentation
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedParameter
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalConnected
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexCuspidal
import Langlands.Representation.RealReductive.ConnectedInnerType

/-! # Embedding tempered representations of complex split groups of types B and C -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

universe w
variable (b : Family) (n : ℕ)

/-- The coordinate torus parametrizes the full Levi of the complete flag.
The first half of the paired entries recovers the torus coordinates. -/
theorem bcBorel_levi_parameters :
    ∃ ι : (Fin n → ℂˣ) →* (bcBorel b n).pair.leviSubgroup,
      Continuous ι ∧ Function.Surjective ι ∧
      ∀ t i, ((bcComplex b n).toUnits (ι t)).val (row b i) (row b i) = (t i : ℂ) := by
  let f := bcDiag b n
  have hf (t : Fin n → ℂˣ) : f t ∈ (bcBorel b n).pair.leviSubgroup := by
    apply ((bcBorel b n).mem_levi_iff_diagonal (borelLabel_injective _) _).mpr
    exact Matrix.isDiag_diagonal fun x => (weight b x t : ℂ)
  refine ⟨f.codRestrict _ hf, ?_, ?_, ?_⟩
  · exact (continuous_bcDiag b n).subtype_mk _
  · intro g
    have hg := ((torusStatement ℂ b n).2.2 g.val).mpr
      (fun _ _ h => bcBorel_levi_offDiag b n g.property h)
    obtain ⟨t,ht⟩ := hg
    exact ⟨t, Subtype.ext (Subtype.ext ht)⟩
  · intro t i
    change Matrix.diagonal (fun x => (weight b x t : ℂ)) (row b i) (row b i) = _
    rw [Matrix.diagonal_apply_eq, weight_row_eq]

private theorem bcInducing_coordinates (d : Fin n → ComplexCharacterData)
    (m : (bcBorel b n).pair.zeroLeviSubgroup) (t : Fin n → ℂˣ)
    (h : ∀ i, ((bcComplex b n).toUnits m).val (row b i) (row b i) = (t i : ℂ)) :
    bcInducing b (dataCharacter d) m = ∏ i, (d i).character (t i) := by
  rw [bcInducing_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (d i).character (Units.ext (h i))

/-- Embedding in the specified normalized induction with unitary character data. -/
theorem bcTemperedEmbedding : BCTemperedEmbeddingStatement.{w} b n := by
  intro _ _ μ _ π hirr hu htemp
  have : ConnectedSpace (points b n ℂ) := bc_connectedSpace b n
  let P := bcBorel b n
  have hl := borelLabel_injective (size b n)
  have hc : ∀ Q : ParabolicPair (bcComplex b n), Q.IsCuspidal → Q.IsMinimal :=
    (bcLie b n ℂ (isPositive_ofStar_complexMatrix _)).isMinimal_of_complex rfl
  have hab (x y : P.pair.zeroLeviSubgroup) : x * y = y * x :=
    Subtype.ext (congrArg (fun z : P.pair.leviSubgroup => z.val)
      (P.levi_commute hl ⟨x,x.2.1⟩ ⟨y,y.2.1⟩).eq)
  obtain ⟨χ,hχ,ν,hunit,him,e,he⟩ := temperedCharacterEmbedding P.pair
    (P.minimal_of_injective hl) (bcComplex b n).isInnerType_of_connectedSpace hc hab μ π hirr hu htemp
  obtain ⟨ι,hi,hs,hrow⟩ := bcBorel_levi_parameters b n
  obtain ⟨d,hd,hδ,hν⟩ := exists_unitary_flag_data P hl (bcBorel_splitPart_im b) (row b)
    ι hi hs hrow (fun d => bcInducing b (dataCharacter d)) (bcInducing_coordinates b n)
    χ hχ ν hunit him
  subst χ ν
  exact ⟨d,hd,e,he⟩

/-- Irreducibility upgrades the isometric embedding to unitary equivalence. -/
theorem bcTemperedPresentation_of_irreducible (hi : BCPrincipalSeriesIrreducibleStatement b n) :
    BCTemperedPresentationStatement.{w} b n := by
  intro _ _ μ _ π hirr hu ht
  obtain ⟨d,hd,e,he⟩ := bcTemperedEmbedding b n μ π hirr hu ht
  exact ⟨d,hd,LinearIsometryEquiv.ofSurjective e
    (HilbertRepresentation.surjective_of_isometry_intertwines (σ := π) hirr.1 (hi d hd) e he),he⟩

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
