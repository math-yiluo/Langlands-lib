import Langlands.AbelianScheme.RegularModel.CurveGeometricGenusComponentsStatement
import Langlands.AbelianScheme.RegularModel.GeometricComponentPartition
import Langlands.AbelianScheme.RegularModel.ReducedNormalizationGenus
import Langlands.AbelianScheme.RegularModel.SmoothLocusComponentwiseNormalization

/-! # Additivity of geometric genus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped BigOperators

namespace Langlands.AbelianScheme

/-- Geometric genus is the first cohomology dimension of the componentwise
normalization of the reduced extension to the algebraic closure. -/
theorem curveGeometricGenus_eq_arithmeticGenus_reducedNormalization
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] :
    let L := AlgebraicClosure k
    let b := Spec.algebraMap k L
    let Z := pullback p b
    let R := Z.nilradical.subscheme
    let q := Z.nilradical.subschemeι ≫ pullback.snd p b
    let : R.reducedNormalization.Over (Spec (.of L)) := ⟨R.fromReducedNormalization ≫ q⟩
    curveGeometricGenus p = Scheme.arithmeticGenus L R.reducedNormalization := by
  let L := AlgebraicClosure k
  let b := Spec.algebraMap k L
  let Z := pullback p b
  let R := Z.nilradical.subscheme
  let q := Z.nilradical.subschemeι ≫ pullback.snd p b
  let : IsProper q := inferInstanceAs (IsProper (Z.nilradical.subschemeι ≫ pullback.snd p b))
  let : IsReduced R := isReduced_nilradical_subscheme Z
  let : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian q
  let : LocallyOfFinitePresentation q :=
    Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing q
  obtain ⟨e, he⟩ := exists_smoothLocusNormalization_iso_reducedNormalization q
  exact arithmeticGenus_eq_of_comp_iso
    (fromSmoothLocusNormalization q ≫ q) (R.fromReducedNormalization ≫ q) e
    (by rw [← Category.assoc, he])

/-- Geometric genus adds over the reduced induced irreducible components of a
proper scheme. -/
theorem curveGeometricGenus_eq_sum_components
    (k : Type u) [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p]
    (n : ℕ) (e : Fin n ≃ ↥(irreducibleComponents Y))
    (C : Fin n → Scheme.{u}) (f : ∀ i, C i ⟶ Y)
    (hf : ∀ i, IsClosedImmersion (f i)) (hC : ∀ i, IsIntegral (C i))
    (hR : ∀ i, Set.range (f i) = (e i).1) :
    curveGeometricGenus p = ∑ i, (by
      let : IsClosedImmersion (f i) := hf i
      exact curveGeometricGenus (f i ≫ p)) := by
  let L := AlgebraicClosure k
  let b := Spec.algebraMap k L
  let Z := pullback p b
  let R := Z.nilradical.subscheme
  let q := Z.nilradical.subschemeι ≫ pullback.snd p b
  let X (i : Fin n) := (pullback (f i ≫ p) b).nilradical.subscheme
  let qᵢ (i : Fin n) := (pullback (f i ≫ p) b).nilradical.subschemeι ≫ pullback.snd (f i ≫ p) b
  let : IsProper q := inferInstanceAs (IsProper (Z.nilradical.subschemeι ≫ pullback.snd p b))
  let : R.reducedNormalization.Over (Spec (.of L)) := ⟨R.fromReducedNormalization ≫ q⟩
  let : ∀ i, IsClosedImmersion (f i) := hf
  obtain ⟨g, E, hg, hgq, hE⟩ := exists_reduced_fieldExtension_component_partition k L p e C f hf hC hR
  calc
    curveGeometricGenus p = Scheme.arithmeticGenus L R.reducedNormalization :=
      curveGeometricGenus_eq_arithmeticGenus_reducedNormalization p
    _ = ∑ i, let : (X i).reducedNormalization.Over (Spec (.of L)) :=
          ⟨(X i).fromReducedNormalization ≫ g i ≫ q⟩
        Scheme.arithmeticGenus L (X i).reducedNormalization :=
      arithmeticGenus_reducedNormalization_eq_sum_partition q X g hg E hE
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [curveGeometricGenus_eq_arithmeticGenus_reducedNormalization]
      exact arithmeticGenus_eq_of_comp_iso
        ((X i).fromReducedNormalization ≫ g i ≫ q) ((X i).fromReducedNormalization ≫ qᵢ i)
        (Iso.refl _) (by
          exact (Category.id_comp _).trans
            (congrArg ((X i).fromReducedNormalization ≫ ·) (hgq i).symm))

end Langlands.AbelianScheme
