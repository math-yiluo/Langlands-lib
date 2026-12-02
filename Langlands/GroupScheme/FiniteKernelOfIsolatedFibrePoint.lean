import Langlands.AbelianScheme.Kernel
import Langlands.GroupScheme.ReducedSubgroup
import Langlands.GroupScheme.AlgClosedFiniteKernelHomIsogeny
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Finite kernels from a point isolated in its fibre

Over an algebraically closed field `k`, let `f : G ⟶ H` be a homomorphism of group schemes with
`G` locally of finite type and quasi-compact over `k`. If some closed point `x₀` of `G` has no
proper generalization in its fibre `f⁻¹(f x₀)`, then the kernel of `f` is finite over `k`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

namespace Langlands.GroupScheme

/-- A Noetherian quasi-sober `T₁` space is finite: its finitely many irreducible components are
closures of points, hence singletons. -/
theorem finite_of_noetherianSpace_of_t1Space (X : Type*) [TopologicalSpace X]
    [NoetherianSpace X] [QuasiSober X] [T1Space X] : Finite X := by
  have hsing : ∀ Z ∈ irreducibleComponents X, ∃ x, Z = {x} := by
    intro Z hZ
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    refine ⟨x, ?_⟩
    rw [← hx.def, closure_singleton]
  rw [← Set.finite_univ_iff, ← sUnion_irreducibleComponents]
  refine NoetherianSpace.finite_irreducibleComponents.sUnion fun Z hZ => ?_
  obtain ⟨x, rfl⟩ := hsing Z hZ
  exact Set.finite_singleton x

/-- The property of a point being isolated in its fibre among its generalizations is transported
by automorphisms of source and target intertwined by the morphism. -/
theorem isolatedInFibre_of_iso {X Y : Scheme.{u}} {f : X ⟶ Y} (α : X ≅ X) (β : Y ≅ Y)
    (h : α.hom ≫ f = f ≫ β.hom) {x : X} (hx : ∀ y : X, y ⤳ x → f y = f x → y = x) :
    ∀ y : X, y ⤳ α.hom x → f y = f (α.hom x) → y = α.hom x := by
  have hα : ∀ p : X, α.inv (α.hom p) = p := fun p => by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have hα' : ∀ p : X, α.hom (α.inv p) = p := fun p => by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  have hβ : ∀ p : Y, β.inv (β.hom p) = p := fun p => by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  have hf : ∀ p : X, f (α.hom p) = β.hom (f p) := fun p => by
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  intro y hy hfy
  have h1 : α.inv y ⤳ x := by
    have := hy.map α.inv.continuous
    rwa [hα] at this
  have h2 : f (α.inv y) = f x := by
    have : β.hom (f (α.inv y)) = β.hom (f x) := by
      rw [← hf, ← hf, hα', hfy]
    have := congrArg β.inv this
    rwa [hβ, hβ] at this
  have := hx _ h1 h2
  rw [← this, hα']

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field, isolation of one closed point in its fibre propagates by
right translations to every closed point. -/
theorem isolatedInFibre_of_closedPoint {G H : Grp (Over (Spec (CommRingCat.of k)))} (f : G ⟶ H)
    [LocallyOfFiniteType G.X.hom]
    (x₀ : G.X.left) (hx₀ : IsClosed ({x₀} : Set G.X.left))
    (hiso : ∀ y : G.X.left, y ⤳ x₀ → f.hom.hom.left y = f.hom.hom.left x₀ → y = x₀)
    (w : G.X.left) (hw : IsClosed ({w} : Set G.X.left)) :
    ∀ y : G.X.left, y ⤳ w → f.hom.hom.left y = f.hom.hom.left w → y = w := by
  let x' : 𝟙_ _ ⟶ G.X := Over.homMk _ ((pointEquivClosedPoint G.X.hom).symm ⟨x₀, hx₀⟩).2
  let y' : 𝟙_ _ ⟶ G.X := Over.homMk _ ((pointEquivClosedPoint G.X.hom).symm ⟨w, hw⟩).2
  let α := (GrpObj.mulRight x').symm ≪≫ GrpObj.mulRight y'
  let β := (GrpObj.mulRight (x' ≫ f.hom.hom)).symm ≪≫ GrpObj.mulRight (y' ≫ f.hom.hom)
  have hinv : (GrpObj.mulRight x').inv ≫ f.hom.hom =
      f.hom.hom ≫ (GrpObj.mulRight (x' ≫ f.hom.hom)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, HomIsogeny.translation_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hαβ : α.hom ≫ f.hom.hom = f.hom.hom ≫ β.hom := by
    simp only [α, β, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [HomIsogeny.translation_naturality, ← Category.assoc, hinv, Category.assoc]
  have hαx : α.hom.left x₀ = w := by
    have hα : x' ≫ α.hom = y' := ReducedSubgroup.point_comp_mulRight x' y'
    have hx' : x'.left (IsLocalRing.closedPoint k) = x₀ :=
      congrArg Subtype.val ((pointEquivClosedPoint G.X.hom).apply_symm_apply ⟨x₀, hx₀⟩)
    have hy' : y'.left (IsLocalRing.closedPoint k) = w :=
      congrArg Subtype.val ((pointEquivClosedPoint G.X.hom).apply_symm_apply ⟨w, hw⟩)
    have h := congrArg
      (fun g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X => g.left (IsLocalRing.closedPoint k)) hα
    rw [← hx', ← hy']
    exact h
  have key := isolatedInFibre_of_iso (f := f.hom.hom.left) ((Over.forget _).mapIso α)
    ((Over.forget _).mapIso β) (congrArg (fun g => g.left) hαβ) hiso
  simpa only [Functor.mapIso_hom, Over.forget_map, hαx] using key

/-- **Finite kernel from an isolated fibre point.** Let `f : G ⟶ H` be a homomorphism of group
schemes over an algebraically closed field `k`, with `G` locally of finite type and
quasi-compact over `k`. If some closed point `x₀` of `G` is the only point of its fibre
`f⁻¹(f x₀)` specializing to `x₀`, then the kernel of `f` is finite over `k`. -/
theorem isFinite_kernel_of_isolatedInFibre {G H : Grp (Over (Spec (CommRingCat.of k)))}
    (f : G ⟶ H) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (x₀ : G.X.left) (hx₀ : IsClosed ({x₀} : Set G.X.left))
    (hiso : ∀ y : G.X.left, y ⤳ x₀ → f.hom.hom.left y = f.hom.hom.left x₀ → y = x₀) :
    IsFinite (kernel f).X.hom := by
  let incl := (kernelι f).hom.hom.left
  have hpb := kernel_isPullback_scheme f
  have : IsClosedImmersion incl := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  let e : H.X.left := η[H.X].left (IsLocalRing.closedPoint k)
  have hrange : Set.range η[H.X].left = {e} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact congrArg _ (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)
  have he : IsClosed ({e} : Set H.X.left) :=
    hrange ▸ η[H.X].left.isClosedEmbedding.isClosed_range
  have hfz : ∀ z : (kernel f).X.left, f.hom.hom.left (incl z) = e := by
    intro z
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]
    exact congrArg _ (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)
  have hclosed : ∀ z : (kernel f).X.left, IsClosed ({z} : Set (kernel f).X.left) := by
    intro z
    obtain ⟨w, hw, hwc⟩ := (isClosed_closure (s := ({incl z} : Set G.X.left))).exists_closed_singleton
      ⟨incl z, subset_closure rfl⟩
    have hsp : incl z ⤳ w := specializes_iff_mem_closure.mpr hw
    have hfw : f.hom.hom.left w = e := by
      have := hsp.map f.hom.hom.left.continuous
      rw [hfz] at this
      exact this.mem_closed he rfl
    have heq := isolatedInFibre_of_closedPoint f x₀ hx₀ hiso w hwc (incl z) hsp (by rw [hfz, hfw])
    rw [incl.isClosedEmbedding.isClosed_iff_image_isClosed, Set.image_singleton, heq]
    exact hwc
  have hw := Over.w (kernelι f).hom.hom
  have : LocallyOfFiniteType (kernel f).X.hom := by
    rw [← hw]; infer_instance
  have : QuasiCompact (kernel f).X.hom := by
    rw [← hw]; infer_instance
  have : CompactSpace (kernel f).X.left :=
    QuasiCompact.compactSpace_of_compactSpace (kernel f).X.hom
  have : IsNoetherian (kernel f).X.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (kernel f).X.hom }
  have : T1Space (kernel f).X.left := ⟨hclosed⟩
  have := finite_of_noetherianSpace_of_t1Space (kernel f).X.left
  have : LocallyQuasiFinite (kernel f).X.hom :=
    locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun _ => Set.toFinite _
  have : IsLocallyArtinian (Spec (CommRingCat.of k)) := by
    rw [Scheme.isLocallyArtinianScheme_Spec]; infer_instance
  exact IsFinite.of_locallyQuasiFinite _

end Langlands.GroupScheme
