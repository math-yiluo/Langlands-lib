import Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityStatement
import Langlands.AlgebraicGeometry.Picard.FieldPicardSheafRepresentabilityProof
import Langlands.AlgebraicGeometry.Picard.LocalComparisonProof
import Langlands.AlgebraicGeometry.Picard.RelativePicardSheaf

/-!
# Representability of the Picard functor of a proper scheme over a field: proof

The Library proves representability of the fppf Picard sheaf
`Langlands.AlgebraicGeometry.Picard.RelativePicard.classSheafPresheaf`, built from classes of
tensor-invertible sheaves of modules (`fieldPicardSheafRepresentability`). This module
identifies the Picard presheaf `AlgebraicGeometry.picardPresheaf` of the WeilConjectures
package, built from classes of locally trivial sheaves of modules, with
`RelativePicard.classPresheaf`. It sheafifies the identification and transports the
representation.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.Picard

variable {X Y S : Scheme.{u}}

/-- A sheaf of modules is locally free of rank one (local triviality after restriction to
opens) if and only if it is invertible in the sense of `SheafOfModules.IsInvertible`, the
notion used by the Picard group `AlgebraicGeometry.Scheme.Pic` of the WeilConjectures package
(local triviality over the opens of a cover). -/
theorem isLocallyFreeRankOne_iff_isInvertible (M : X.Modules) :
    IsLocallyFreeRankOne M ↔ SheafOfModules.IsInvertible M := by
  constructor
  · intro h
    choose U hU e using h
    refine SheafOfModules.isInvertible_of_forall_over_unit (M := M) U ?_ fun x => ?_
    · rw [Opens.coversTop_iff]
      exact TopologicalSpace.IsOpenCover.mk
        (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩)
    · exact ⟨Scheme.Modules.overIsoUnitOfPullbackIotaIso
        (((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app M).symm ≪≫ (e x).some)⟩
  · intro h x
    have := h
    obtain ⟨U, hx, ⟨e⟩⟩ := Scheme.Modules.exists_mem_over_iso_unit M x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫
      Scheme.Modules.pullbackIotaUnitIsoOfOverIso e⟩⟩

/-- A sheaf of modules has a tensor inverse if and only if it is invertible in the sense of
`SheafOfModules.IsInvertible`. -/
theorem tensorInvertible_iff_isInvertible (M : X.Modules) :
    Langlands.CategoryTheory.TensorInvertible M ↔ SheafOfModules.IsInvertible M :=
  (locallyFreeRankOneIffTensorInvertible X M).trans (isLocallyFreeRankOne_iff_isInvertible M)

variable (X) in
/-- The comparison map `Pic X → Group X` from the Picard group of the WeilConjectures package
to the Library's Picard group: both are sets of isomorphism classes of invertible sheaves. -/
def picToGroup (L : X.Pic) : Group X :=
  classOf X ⟨(fromSkeleton X.Modules).obj L.val,
    (tensorInvertible_iff_isInvertible _).2 L.isInvertible⟩

theorem picToGroup_injective : Function.Injective (picToGroup X) := fun _ _ h =>
  Scheme.Pic.eq_iff_nonempty_iso.2 ((classOf_eq_iff X _ _).1 h)

theorem picToGroup_surjective : Function.Surjective (picToGroup X) := by
  intro x
  let M := Group.representative X x
  have := (tensorInvertible_iff_isInvertible _).1 M.property
  refine ⟨Scheme.Pic.mk M.obj, ?_⟩
  refine Eq.trans ?_ (Group.classOf_representative X x)
  exact (classOf_eq_iff X _ _).2 ⟨fromSkeletonToSkeletonIso M.obj⟩

theorem picToGroup_bijective : Function.Bijective (picToGroup X) :=
  ⟨picToGroup_injective, picToGroup_surjective⟩

/-- The comparison map is compatible with pullback. -/
theorem picToGroup_map (g : X ⟶ Y) (L : Y.Pic) :
    picToGroup X (Scheme.Pic.map g L) = Group.pullback g (picToGroup Y L) := by
  rw [picToGroup, picToGroup, Group.pullback_classOf]
  exact (classOf_eq_iff X _ _).2 ⟨fromSkeletonToSkeletonIso _⟩

/-- Pullback of classes along an isomorphism of schemes is bijective. -/
theorem pic_map_bijective_of_iso (e : X ≅ Y) : Function.Bijective (Scheme.Pic.map e.hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨Scheme.Pic.map e.inv, fun L => ?_, fun L => ?_⟩
  · rw [← Scheme.Pic.map_comp, Iso.inv_hom_id, Scheme.Pic.map_id]
  · rw [← Scheme.Pic.map_comp, Iso.hom_inv_id, Scheme.Pic.map_id]

/-- The identification `T ×_S X ≅ X ×_S T` is compatible with the base change maps. -/
@[reassoc]
theorem relativeSpace_map_pullbackSymmetry_hom (f : X ⟶ S) {T U : Over S} (h : T ⟶ U) :
    (relativeSpace f).map h ≫ (pullbackSymmetry U.hom f).hom =
      (pullbackSymmetry T.hom f).hom ≫ baseChangeMap f h := by
  apply pullback.hom_ext <;> simp [relativeSpace, Over.pullback, baseChangeMap]

/-- The Picard presheaf `T ↦ Pic (X ×_S T)` of the WeilConjectures package is isomorphic to
the Library's presheaf `RelativePicard.classPresheaf` of classes of invertible sheaves on
`T ×_S X`. -/
def picardPresheafIsoClassPresheaf (f : X ⟶ S) :
    picardPresheaf f ≅ RelativePicard.classPresheaf f :=
  NatIso.ofComponents (fun T => Equiv.toIso (Equiv.ofBijective
      (fun L : (pullback f T.unop.hom).Pic =>
        picToGroup _ (Scheme.Pic.map (pullbackSymmetry T.unop.hom f).hom L))
      (picToGroup_bijective.comp (pic_map_bijective_of_iso _))))
    fun {T U} h => by
      ext L
      change picToGroup _ (Scheme.Pic.map (pullbackSymmetry U.unop.hom f).hom
          (Scheme.Pic.map (baseChangeMap f h.unop) L)) =
        Group.pullback ((relativeSpace f).map h.unop)
          (picToGroup _ (Scheme.Pic.map (pullbackSymmetry T.unop.hom f).hom L))
      rw [← picToGroup_map, ← Scheme.Pic.map_comp, ← Scheme.Pic.map_comp,
        relativeSpace_map_pullbackSymmetry_hom]
      rfl

/-- The relative Picard functor `Pic_{X/S}` of the WeilConjectures package is isomorphic to the
Library's fppf Picard sheaf `RelativePicard.classSheafPresheaf`. -/
def picardFunctorIsoClassSheafPresheaf (f : X ⟶ S) :
    (picardFunctor f).obj ≅ RelativePicard.classSheafPresheaf f :=
  (sheafToPresheaf _ _).mapIso ((presheafToSheaf (Scheme.fppfTopology.over S)
    (Type (u + 1))).mapIso (picardPresheafIsoClassPresheaf f))

/-- **Representability of the Picard functor over a field** (Murre, Oort; Bosch, Lütkebohmert
and Raynaud, *Néron models*, §8.2, Theorem 3), transported from
`fieldPicardSheafRepresentability`. -/
theorem fieldPicardFunctorRepresentability :
    FieldPicardFunctorRepresentabilityStatement.{u} := by
  intro k _ Y p hp
  obtain ⟨P, hsep, hlft, ⟨e⟩⟩ := fieldPicardSheafRepresentability k (Over.mk p) hp
  exact ⟨P, hsep, hlft, ⟨e.ofIso (picardFunctorIsoClassSheafPresheaf p).symm⟩⟩

end Langlands.AlgebraicGeometry.Picard
