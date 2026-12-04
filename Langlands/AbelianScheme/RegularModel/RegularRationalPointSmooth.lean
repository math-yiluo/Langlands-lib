import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.AlgebraicGeometry.RelativeFibreClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import WeilConjectures.AlgebraicGeometry.ZeroLocusSubschemeRegular

/-! # A regular rational point is smooth -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry in
private theorem isIso_fromSpecResidueField_closedPoint {k : Type u} [Field k] :
    IsIso ((Spec (.of k)).fromSpecResidueField (closedPoint k)) := by
  let e := closedPointResidueSpecIso k
  let b := Spec.algebraMap k (ResidueField k)
  let : IsIso (CommRingCat.ofHom (residue k)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(residue k).injective, residue_surjective⟩
  let : IsIso b := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (residue k))))
  let : IsIso (e.hom ≫ (Spec (.of k)).fromSpecResidueField (closedPoint k)) := by
    rw [closedPointResidueSpecIso_hom_fromSpecResidueField]
    exact ‹IsIso b›
  exact IsIso.of_isIso_comp_left e.hom _

private theorem isField_stalk_of_iso_spec {k : Type u} [Field k] {Y : Scheme.{u}}
    (e : Y ≅ Spec (.of k)) (y : Y) : IsField (Y.presheaf.stalk y) := by
  let e' := asIso (e.hom.stalkMap y)
  have he : e.hom y = closedPoint k := Subsingleton.elim _ _
  let a := (Spec (.of k)).presheaf.stalkCongr (.of_eq he) ≪≫ stalkClosedPointIso (.of k)
  exact (e'.symm ≪≫ a).commRingCatIsoToRingEquiv.isField (Field.toIsField k)

/-- A rational point of a scheme locally of finite presentation over a field
belongs to the smooth locus if its local ring is regular. -/
theorem mem_smoothLocus_of_isRegularLocalRing_of_section
    {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))
    [IsSeparated p] [LocallyOfFinitePresentation p] (r : Spec (.of k) ⟶ Y)
    (hr : r ≫ p = 𝟙 _) (hreg : IsRegularLocalRing (Y.presheaf.stalk (r (closedPoint k)))) :
    r (closedPoint k) ∈ p.smoothLocus := by
  let y := r (closedPoint k)
  let L := AlgebraicClosure k
  let b := Spec.algebraMap k L
  let Z : Scheme := pullback p b
  let a := pullback.fst p b
  let q := pullback.snd p b
  let : IsClosedImmersion (r ≫ p) := hr.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of k))))
  let : IsClosedImmersion r := IsClosedImmersion.of_comp r p
  let u := Y.fromSpecResidueField y
  let v := Spec.map (r.residueFieldMap (closedPoint k))
  let eᵣ := Langlands.AlgebraicGeometry.residueFieldIsoOfSurjectiveOnStalks r (closedPoint k)
  let : IsIso v := (Scheme.Spec.mapIso eᵣ.op).isIso_hom
  have huv : v ≫ u = (Spec (.of k)).fromSpecResidueField (closedPoint k) ≫ r :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField r (closedPoint k)
  let : IsIso ((Spec (.of k)).fromSpecResidueField (closedPoint k)) := isIso_fromSpecResidueField_closedPoint
  let : IsIso (v ≫ (u ≫ p)) := by rw [← Category.assoc, huv, Category.assoc, hr, Category.comp_id]; infer_instance
  let : IsIso (u ≫ p) := IsIso.of_isIso_comp_left v _
  let e : a.fiber y ≅ Spec (.of L) :=
    pullbackSymmetry a u ≪≫ pullbackRightPullbackFstIso p b u ≪≫ asIso (pullback.snd (u ≫ p) b)
  have hpb : IsPullback a q p b := IsPullback.of_hasPullback p b
  have hb : Surjective b := ⟨fun _ ↦ ⟨closedPoint L, Subsingleton.elim _ _⟩⟩
  have ha : Surjective a := MorphismProperty.of_isPullback hpb.flip hb
  obtain ⟨z, hz⟩ := ha.surj y
  have hfield : IsField ((a.fiber (a z)).presheaf.stalk (a.asFiber z)) := by
    let e' : a.fiber (a z) ≅ Spec (.of L) := hz.symm ▸ e
    exact isField_stalk_of_iso_spec e' _
  let R := Y.presheaf.stalk (a z)
  let T := Z.presheaf.stalk z
  let f := (a.stalkMap z).hom
  let : Flat b := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  let : Flat a := MorphismProperty.of_isPullback hpb.flip (inferInstance : Flat b)
  let : Algebra R T := f.toAlgebra
  let : Module.Flat R T := Flat.stalkMap a z
  let : IsLocalHom (algebraMap R T) := a.toLRSHom.prop z
  let : IsRegularLocalRing R := by
    change IsRegularLocalRing (Y.presheaf.stalk (a z))
    rw [hz]
    exact hreg
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  let J := (maximalIdeal R).map f
  let : Field (T ⧸ J) := ((quotientStalkEquivFiberStalk a z).isField hfield).toField
  have hmax : J = maximalIdeal T :=
    (Ideal.mk_ker (I := J)).symm.trans (IsLocalRing.ker_eq_maximalIdeal _ Ideal.Quotient.mk_surjective)
  let : IsRegularLocalRing T := IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmax
  have hs : z ∈ q.smoothLocus := q.mem_smoothLocus_of_isRegularLocalRing_of_perfectField
  rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hpb (Or.inr ‹Flat b›)] at hs
  have hza : a z ∈ p.smoothLocus := hs
  change y ∈ p.smoothLocus
  exact hz ▸ hza

end Langlands.AbelianScheme
