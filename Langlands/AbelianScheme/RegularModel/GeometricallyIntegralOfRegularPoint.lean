import Langlands.AbelianScheme.RegularModel.RegularRationalPointSmooth
import Langlands.AlgebraicGeometry.GeometricallyReducedImage
import Langlands.AlgebraicGeometry.LangWeil.UniformLangWeilOfFamilyProof
import Langlands.AlgebraicGeometry.SmoothPointedGeometricConnectedness

/-! # Geometric integrality from a regular rational point -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing

namespace Langlands.AbelianScheme

/-- A proper integral scheme over a field with a regular rational point is
geometrically integral. -/
theorem geometricallyIntegral_of_regular_rationalPoint
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (p : C ⟶ Spec (.of k)) [IsProper p] [LocallyOfFinitePresentation p]
    (r : Spec (.of k) ⟶ C) (hr : r ≫ p = 𝟙 _)
    (hreg : IsRegularLocalRing (C.presheaf.stalk (r (closedPoint k)))) :
    GeometricallyIntegral p := by
  let U := p.smoothLocus
  let j := U.ι
  have hrU : r (closedPoint k) ∈ U := mem_smoothLocus_of_isRegularLocalRing_of_section p r hr hreg
  have hrange : Set.range r ⊆ Set.range j := by
    rw [show Set.range j = (U : Set C) from U.range_ι]
    rintro y ⟨z, rfl⟩
    exact (Subsingleton.elim z (closedPoint k)).symm ▸ hrU
  let rU := IsOpenImmersion.lift j r hrange
  have hrUcomp : rU ≫ (j ≫ p) = 𝟙 _ := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, hr]
  let : Nonempty U.toScheme := ⟨⟨r (closedPoint k), hrU⟩⟩
  let : IrreducibleSpace U.toScheme := j.isOpenEmbedding.irreducibleSpace
  let : Smooth (j ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    simp [j, U]
  have hconn := Langlands.AlgebraicGeometry.geometricallyConnected_of_smooth_connected_section
    (j ≫ p) rU hrUcomp
  let : GeometricallyIrreducible (j ≫ p) :=
    Langlands.AlgebraicGeometry.LangWeil.geometricallyIrreducible_of_smooth_of_geometricallyConnected
      (j ≫ p) inferInstance hconn
  let : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  let : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian p
  let : IsNoetherian C := {}
  let : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  let : IsSchemeTheoreticallyDominant j := IsSchemeTheoreticallyDominant.of_isDominant j
  let : GeometricallyReduced (j ≫ p) := Smooth.geometricallyReduced _
  let : GeometricallyReduced p :=
    Langlands.SchemeImageGeometry.geometricallyReduced_of_schematicallyDominant j p
  let : GeometricallyIrreducible p := by
    refine ⟨fun L _ b Y a q h ↦ ?_⟩
    let f := pullback.fst j a
    let j' := pullback.snd j a
    have h₀ : IsPullback f j' j a := IsPullback.of_hasPullback j a
    let : Flat b := by
      rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
      let R := Γ(Spec (.of k), ⊤)
      let T := Γ(Spec (.of L), ⊤)
      let : Field R := ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.isField
        (Field.toIsField k)).toField
      let : Algebra R T := b.appTop.hom.toAlgebra
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    let : Flat a := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
    let : IrreducibleSpace (pullback j a : Scheme.{u}) :=
      GeometricallyIrreducible.geometrically_irreducibleSpace b f (j' ≫ q) (h₀.paste_vert h)
    have hJ : IsIrreducible (Set.range j') := by
      simpa only [Set.image_univ] using
        (IrreducibleSpace.isIrreducible_univ _).image j' j'.continuous.continuousOn
    have hη : genericPoint C ∈ Set.range j := by
      rw [show Set.range j = (U : Set C) from U.range_ι]
      exact ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr
        ⟨r (closedPoint k), Set.mem_univ _, hrU⟩
    have hdense : Dense (Set.range j') := by
      intro y
      obtain ⟨y', hy'y, hy'⟩ := Flat.generalizingMap a (genericPoint_specializes (a y))
      have hmem : y' ∈ Set.range j' := by
        rw [Scheme.Pullback.range_snd]
        change a y' ∈ Set.range j
        rw [hy']
        exact hη
      exact closure_mono (Set.singleton_subset_iff.mpr hmem)
        (specializes_iff_mem_closure.mp hy'y)
    show IrreducibleSpace Y
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_eq]
    exact hJ.closure
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible p

end Langlands.AbelianScheme
