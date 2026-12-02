import Langlands.AbelianScheme.ProperDvrModel
import Langlands.AlgebraicGeometry.DvrStableNormalization.FlatSurjective
import WeilConjectures.Compactification.BoundaryPreparation
import WeilConjectures.Compactification.NagataCompactification
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Proper flat models over a discrete valuation ring -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- The scheme-theoretically dense Nagata compactification of a proper scheme
over the fraction field gives a proper flat model over the discrete valuation ring. -/
noncomputable def ProperDvrModel.ofProper
    (R : Type u) {K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) [IsProper c] : ProperDvrModel (V := R) c := by
  let g := Spec.algebraMap R K
  have : IsOpenImmersion g := Langlands.AlgebraicGeometry.isOpenImmersion_spec_fractionRing_of_dvr R K
  have : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  let p := (NagataCompactification (c ≫ g)).denseRefinement
  have : IsSchemeTheoreticallyDominant p.i :=
    (NagataCompactification (c ≫ g)).isSchemeTheoreticallyDominant_denseRefinement_i
  have : QuasiCompact p.i := p.quasiCompact_openImmersion inferInstance
  let e := IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) K
  let eSpec : Spec (.of K) ⟶ Spec (.of (FractionRing R)) :=
    Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have heSpec : eSpec ≫ Spec.algebraMap R (FractionRing R) = g := by
    change Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) =
        Spec.map (CommRingCat.ofHom (algebraMap R K))
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact e.commutes r
  have hpFlat : Flat p.g :=
    DvrStableNormalization.flat_of_injective_generic p.g p.i
      (c ≫ eSpec) (by rw [← p.comm, Category.assoc, heSpec]) (fun U ↦ p.i.app_injective U.1)
  let t := pullback.lift p.i c p.comm.symm
  have htFst : t ≫ pullback.fst p.g g = p.i := pullback.lift_fst _ _ _
  have htSnd : t ≫ pullback.snd p.g g = c := pullback.lift_snd _ _ _
  have outer : IsPullback (𝟙 C) (t ≫ pullback.snd p.g g) (p.i ≫ p.g) g :=
    IsPullback.of_horiz_isIso_mono ⟨by simpa only [Category.id_comp, htSnd] using p.comm.symm⟩
  have ht : IsPullback (𝟙 C) t p.i (pullback.fst p.g g) :=
    outer.of_bot (by simpa using htFst.symm) (.of_hasPullback _ _)
  have : IsOpenImmersion t := MorphismProperty.of_isPullback (P := @IsOpenImmersion) ht inferInstance
  have : IsSchemeTheoreticallyDominant t := .of_isPullback ht
  have : IsProper (t ≫ pullback.snd p.g g) := htSnd.symm ▸ ‹IsProper c›
  have : IsProper t := IsProper.of_comp t (pullback.snd p.g g)
  have : Surjective t := surjective_of_isDominant_of_isClosed_range t
    (by rw [← Set.image_univ]; exact t.isClosedMap _ isClosed_univ)
  have : IsIso t := (isIso_iff_isOpenImmersion_and_surjective t).mpr ⟨‹_›, ‹_›⟩
  exact
    { carrier := p.Z
      toBase := p.g
      proper := inferInstance
      flat := hpFlat
      genericInclusion := p.i
      genericPullback := IsPullback.of_iso_pullback ⟨p.comm.symm⟩ (asIso t) htFst htSnd }

end Langlands.AlgebraicGeometry
