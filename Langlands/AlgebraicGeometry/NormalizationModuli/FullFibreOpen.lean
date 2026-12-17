import Langlands.AlgebraicGeometry.NormalizationModuli.DiscriminantBound
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers
import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-! # Fibrewise density below a finite cover -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {X Y S Z : Scheme.{u}} {q : Y ⟶ X} {ξ : Z ⟶ Y} {p : X ⟶ S} {I : X.IdealSheafData}

/-- The open in the base of a finite map whose entire preimage lies in `U`. -/
def fullFibreOpen (q : Y ⟶ X) [IsFinite q] (U : Y.Opens) : X.Opens :=
  ⟨(q '' (U : Set Y)ᶜ)ᶜ, (q.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩

lemma preimage_fullFibreOpen (q : Y ⟶ X) [IsFinite q] (U : Y.Opens) :
    q ⁻¹ᵁ fullFibreOpen q U ≤ U := by
  intro y hy
  exact Classical.byContradiction fun hn => hy ⟨y, hn, rfl⟩

lemma mem_of_fibre_generic (f : Y ⟶ S) [LocallyOfFiniteType f] (U : Y.Opens)
    (h : ∀ s : S, Dense (f.fiberι s ⁻¹' (U : Set Y))) (y : Y)
    (hy : ∀ y', y' ⤳ y → f y' = f y → y' = y) : y ∈ U := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f y)) := by
    change LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField (f y)))
    infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f y))
  have hm := scheme_genericPoints_mem_dense_open (f.fiber (f y))
    (U.isOpen.preimage (f.fiberι (f y)).continuous) (h _) ((mem_genericPoints_asFiber_iff f y).mpr hy)
  rwa [Set.mem_preimage, Scheme.Hom.fiberι_asFiber] at hm

/-- The image of the omitted closed locus misses every generic point of every fibre. -/
theorem dense_fullFibreOpen (q : Y ⟶ X) [IsFinite q] (p : X ⟶ S) [LocallyOfFiniteType p]
    (U : Y.Opens) (h : ∀ s : S, Dense ((q ≫ p).fiberι s ⁻¹' (U : Set Y))) :
    FibreGenerizationDense p (fullFibreOpen q U) := by
  apply (fibreGenericPoints_subset_iff p _).mp
  intro x hx
  obtain ⟨s, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
  rintro ⟨y, hy, hey⟩
  apply hy
  apply mem_of_fibre_generic (q ≫ p) U h
  intro y' hsp he
  apply eq_of_specializes_of_base_eq_of_isIntegralHom q hsp
  rw [hey]
  have hps : p (q y') = s := he.trans ((congrArg p hey).trans (p.fiberHomeo s z).2)
  let w := (p.fiberHomeo s).symm ⟨q y', hps⟩
  have hw : p.fiberι s w = q y' := p.fiberι_fiberHomeo_symm s _
  have hwz : w ⤳ z := by
    apply (p.fiberι s).isEmbedding.specializes_iff.mp
    rw [hw, ← hey]
    exact hsp.map q.continuous
  rw [← hw, GenericPointAvoidance.mem_genericPoints_iff.mp hz _ hwz]

/-- The discriminant is an admissible denominator for a simultaneous normalization
whose composite to the smooth curve is flat. -/
theorem IsDiscriminantSheaf.admissible_of_simultaneous [Smooth p] [IsFinite q] [Flat q]
    [LocallyOfFinitePresentation q] [Flat (ξ ≫ q)] (h : IsDiscriminantSheaf q I)
    (hd : IsFiniteRelativeDivisor p I) (hy : IsReducedCurveFamily (q ≫ p))
    (hξ : IsSimultaneousNormalization (q ≫ p) ξ) : IsAdmissible (q ≫ p) ξ (I.comap q) := by
  have := (simultaneousNormalizationFibers _ _ _ _ _ hy hξ).1
  have hs := hξ.2.2.2.1
  rw [← Category.assoc] at hs
  have := stacks_locallyOfFinitePresentation_of_comp (ξ ≫ q) p
  obtain ⟨U, hi, hu⟩ := hξ.2.2.2.2
  exact h.admissible hd U _ (dense_fullFibreOpen q p U hu) (preimage_fullFibreOpen q U)


end Langlands.AlgebraicGeometry.NormalizationModuli
