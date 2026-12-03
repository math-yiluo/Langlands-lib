import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.Geometry.Building.Admissible.LiftCondition
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.Torus.TorsionDetermination.Assembly
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Surjectivity of the lift of a quotient homomorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
  {G H I D C E L : GroupScheme (Spec (CommRingCat.of k))}

/-- The image inclusion of a quotient homomorphism into a connected reductive group is an
isomorphism. -/
theorem IsLiftOfImage.isIso_imageInclusion
    {f : G ⟶ H} {q : G ⟶ I} {j : I ⟶ H} {d : D ⟶ G} {π : C ⟶ D}
    {e : E ⟶ I} {σ : L ⟶ E} {l : C ⟶ L}
    (hl : IsLiftOfImage f q j d π e σ l) (hf : IsQuotientHom f)
    (hH : IsConnectedReductive H) : IsIso j := by
  have : IsClosedImmersion j.hom.hom.left := hl.isClosedSubgroup
  have : Smooth H.X.hom := hH.smooth
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k H.X.left H.X.hom
  have hj : Surjective j.hom.hom.left := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ := hf.2 y
    refine ⟨q.hom.hom.left x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Grp.comp_hom_hom, hl.comp_eq, hx]
  have : IsIso j.hom.hom.left := isIso_of_isClosedImmersion_of_surjective _
  exact TorsionDetermination.isIso_of_isIso_left j

/-- If the composite of a homomorphism of connected reductive groups with a finite
homomorphism is surjective, then the first homomorphism is surjective. -/
theorem surjective_of_surjective_comp_finite {a : C ⟶ L} {b : L ⟶ E}
    [IsFinite b.hom.hom.left] (hC : IsConnectedReductive C) (hL : IsConnectedReductive L)
    (hs : Surjective (a ≫ b).hom.hom.left) : Surjective a.hom.hom.left := by
  let : Smooth C.X.hom := hC.smooth
  let : IsAffineHom C.X.hom := hC.isAffineHom
  let : Smooth L.X.hom := hL.smooth
  let : IsAffineHom L.X.hom := hL.isAffineHom
  let : IsReduced L.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k L.X.left L.X.hom
  let : IsLocallyNoetherian L.X.left := LocallyOfFiniteType.isLocallyNoetherian L.X.hom
  let : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let : GeometricallyIntegral L.X.hom :=
    smoothConnectedAffineGeometry.1 k L hL.smooth hL.isAffineHom hL.connectedSpace
  let : IrreducibleSpace L.X.left :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton L.X.hom
  obtain ⟨x, hx⟩ := hs.surj (b.hom.hom.left (genericPoint L.X.left))
  have hx' : b.hom.hom.left (a.hom.hom.left x) = b.hom.hom.left (genericPoint L.X.left) := hx
  have hgen : genericPoint L.X.left = a.hom.hom.left x := by
    let s : Set L.X.left := b.hom.hom.left ⁻¹' {b.hom.hom.left (genericPoint L.X.left)}
    have hdisc : _root_.IsDiscrete s := b.hom.hom.left.isDiscrete_preimage_singleton _
    let : DiscreteTopology s := isDiscrete_iff_discreteTopology.mp hdisc
    have hsp : (⟨genericPoint L.X.left, rfl⟩ : s) ⤳ ⟨a.hom.hom.left x, hx'⟩ :=
      Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
    exact congrArg Subtype.val (specializes_iff_eq.mp hsp)
  have : IsDominant a.hom.hom.left := by
    refine ⟨fun y => ?_⟩
    exact (genericPoint_specializes y).mem_closed isClosed_closure
      (subset_closure ⟨x, hgen.symm⟩)
  have : LocallyOfFiniteType (a.hom.hom.left ≫ L.X.hom) := (Over.w a.hom.hom).symm ▸
    (inferInstance : LocallyOfFiniteType C.X.hom)
  have : LocallyOfFiniteType a.hom.hom.left :=
    locallyOfFiniteType_of_comp _ L.X.hom
  let : Flat a.hom.hom.left := DominantHomFlat.flat_of_isDominant a
  exact DominantHomFlat.surjective_of_flat a

/-- The lift of the quotient onto the simply connected cover of its image is surjective. -/
theorem IsLiftOfImage.surjective_lift
    {f : G ⟶ H} {q : G ⟶ I} {j : I ⟶ H} {d : D ⟶ G} {π : C ⟶ D}
    {e : E ⟶ I} {σ : L ⟶ E} {l : C ⟶ L}
    (hl : IsLiftOfImage f q j d π e σ l) : Surjective l.hom.hom.left := by
  let hd := hl.cover_source.isDerivedSubgroup
  let he := hl.cover_image.isDerivedSubgroup
  let : Surjective q.hom.hom.left := ⟨hl.isQuotientHom.2⟩
  let : Surjective (hd.map he q).hom.hom.left :=
    hd.surjective_map he q hl.cover_source.isConnectedReductive
      hl.cover_image.isConnectedReductive
  let : Surjective π.hom.hom.left := hl.cover_source.isSimplyConnectedCover.isCentralIsogeny.surjective
  let : IsFinite σ.hom.hom.left := hl.cover_image.isSimplyConnectedCover.isCentralIsogeny.isFinite
  let : IsClosedImmersion e.hom.hom.left := he.1
  let : Mono e := (Grp.forget _).mono_of_mono_map (Over.mono_of_mono_left e.hom.hom)
  have hcomp : l ≫ σ = π ≫ hd.map he q := by
    apply (cancel_mono e).mp
    rw [Category.assoc, Category.assoc, hd.map_comp, hl.lift_comp]
  apply surjective_of_surjective_comp_finite (b := σ)
    hl.cover_source.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    hl.cover_image.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  rw [hcomp, Grp.comp_hom_hom, Over.comp_left]
  infer_instance

end Langlands.GroupScheme
