import Langlands.Ngo.Hitchin.CurveTorsorLifting
import Langlands.GroupScheme.Torus.CurveRationalLifts
import Langlands.Ngo.Hitchin.PicardModel.FrameNeighbourhood
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes
import Langlands.AlgebraicGeometry.SmoothNormalDomainStalks
import Langlands.AnthropicFLT.P2M.Sol.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral
import WeilConjectures.Mathlib.AlgebraicGeometry.FunctionField
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.Mathlib.Topology.KrullDimension

/-! # Lifting torsors on smooth curves with generically toric quotients -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry (componentScheme componentι)
open Langlands.AlgebraicGeometry.LangWeil.SpaceFamily (exists_lift_of_mem_range)
open P2MW.S_GoodReductionJacobian_AbelianSchemePropertyBundle_geometricallyIntegral.S17A0
  (isIntegral_of_smooth_of_connectedSpace)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.CurveTorsorLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {S : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k]
    (f : S ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsSeparated f]

/-- Nonempty opens on the base pull back to nonempty opens on an integral
étale neighbourhood. -/
private theorem nonempty_preimage [IsIntegral S] {D : Scheme.{u}} [Nonempty D]
    (d : D ⟶ S) [Etale d] {O : S.Opens} (ho : (O : Set S).Nonempty) :
    Nonempty (d ⁻¹ᵁ O) := by
  obtain ⟨_, hx, ⟨x, rfl⟩⟩ := (d.isOpenMap.isOpen_range.dense (Set.range_nonempty d)).inter_open_nonempty
    _ O.isOpen ho
  exact ⟨⟨x, hx⟩⟩

private theorem generic_image [IsIntegral S] {D : Scheme.{u}} [IsIntegral D]
    (d : D ⟶ S) [Etale d] {O : S.Opens} (ho : (O : Set S).Nonempty) :
    Set.range (D.fromSpecFunctionField ≫ d) ⊆ (O : Set S) := by
  have := nonempty_preimage d ho
  rintro _ ⟨x, rfl⟩
  exact Scheme.top_le_preimage_fromSpecFunctionField (d ⁻¹ᵁ O) (show x ∈ (⊤ : (Spec D.functionField).Opens) from trivial)

/-- The preimage of the framed open intersects the shrunken neighbourhood
exactly in the domain of a lift, and the removed points are closed in the
whole neighbourhood. -/
private theorem shrink {D : Scheme.{u}} [IsIntegral D] [IsNoetherian D]
    (hdim : topologicalKrullDim D ≤ 1) (V : D.Opens) (W : V.toScheme.Opens)
    (hw : (W : Set V).Nonempty) :
    ∃ T : D.Opens, (V : Set D)ᶜ ⊆ T ∧
      (T : Set D) ∩ (V : Set D) = Set.range (W.ι ≫ V.ι) := by
  let M := Set.range (W.ι ≫ V.ι)
  have hm : IsOpen M := (W.ι ≫ V.ι).isOpenEmbedding.isOpen_range
  have hn : M.Nonempty := ⟨_, ⟨⟨hw.choose, hw.choose_spec⟩, rfl⟩⟩
  have hfin : ((V : Set D) \ M).Finite :=
    (hm.finite_compl_of_topologicalKrullDim_le_one hdim hn).subset fun _ h => h.2
  have hc : IsClosed ((V : Set D) \ M) := by
    have he : ((V : Set D) \ M) = ⋃ x ∈ ((V : Set D) \ M), ({x} : Set D) := by ext; simp
    rw [he]
    exact hfin.isClosed_biUnion fun x hx => hm.isClosed_singleton_of_mem_compl hdim hn hx.2
  refine ⟨⟨_, hc.isOpen_compl⟩, fun _ hx h => hx h.1, ?_⟩
  have hsub : M ⊆ V := by
    rintro _ ⟨x, rfl⟩
    exact (W.ι x).property
  change ((V : Set D) \ M)ᶜ ∩ V = M
  exact Set.Subset.antisymm (fun _ hx => Classical.byContradiction fun h => hx.1 ⟨hx.2, h⟩)
    fun _ hx => ⟨fun h => h.2 hx, hsub hx⟩

variable {G H : GroupScheme S} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (R : FppfTorsor G)

omit [IsSeparated f] in
include f in
/-- Extend a rational point of the torsor over a closed point to a frame on
an integral affine étale neighbourhood. -/
private theorem local_frame (x : S) (hx : IsClosed ({x} : Set S)) :
    ∃ (D : Scheme.{u}) (d : D ⟶ S) (_ : Over.mk d ⟶ R.X),
      IsAffine D ∧ IsIntegral D ∧ Etale d ∧ x ∈ Set.range d := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have := R.affine
  have : Smooth R.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul G R.X
    R.flat R.surjective inferInstance R.isIso_leftSMul
  let z := pointOfClosedPoint f x hx
  have : IsClosedImmersion z := isClosedImmersion_of_comp_eq_id f z (pointOfClosedPoint_comp _ _ _)
  obtain ⟨m, hm⟩ := exists_lift_of_mem_range R.X.hom z (R.X.hom.surjective _)
  obtain ⟨L, l, p, hl, ⟨y, hy⟩, hp, _⟩ := FrameCoordinates.extend_at z R.X.hom m hm
    (IsLocalRing.closedPoint k)
  have : IsLocallyNoetherian L := LocallyOfFiniteType.isLocallyNoetherian (l ≫ f)
  let c := ConnectedComponents.mk y
  let E := componentScheme L c
  let j : E ⟶ L := componentι L c
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (componentι L c))
  have : ConnectedSpace E := inferInstanceAs (ConnectedSpace (componentScheme L c))
  have : IsIntegral E := isIntegral_of_smooth_of_connectedSpace (j ≫ l ≫ f)
  let y' : E := ⟨y, rfl⟩
  obtain ⟨D, hD, hyD, _⟩ := exists_isAffineOpen_mem_and_subset (show y' ∈ (⊤ : E.Opens) from trivial)
  have : Nonempty D := ⟨⟨y', hyD⟩⟩
  refine ⟨D, D.ι ≫ j ≫ l, Over.homMk (D.ι ≫ j ≫ p) (by simp only [Category.assoc, hp]; rfl),
    hD, inferInstance, inferInstance, ⟨⟨y', hyD⟩, ?_⟩⟩
  exact hy.trans (pointOfClosedPoint_apply _ _ _ _)

variable (q : H ⟶ G) [LocallyOfFiniteType q.hom.hom.left] (hq : Surjective q.hom.hom.left)
    {O : S.Opens} (ho : (O : Set S).Nonempty)
    (ht : ∀ {F : Type u} [Field F] (x : Spec (.of F) ⟶ S), Set.range x ⊆ (O : Set S) →
      IsTorus ((baseChange x).obj H) ∧ IsTorus ((baseChange x).obj G) ∧
        IsTorus ((baseChange x).obj (GroupScheme.kernel q)))

include f hq ho ht in
/-- Compare two frames and lift their difference over a dense open of the
punctured neighbourhood. Shrinking away the remaining points of that overlap
makes the lift available on the entire new overlap. -/
private theorem local_chart [IsIntegral S] (U : S.Opens) (hu : (U : Set S).Nonempty)
    (s : Over.mk U.ι ⟶ R.X) (x : S) (hx : x ∉ U) :
    ∃ C : Chart q R s, x ∈ Set.range C.D.hom := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have dim : topologicalKrullDim S ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension f 1
  obtain ⟨D, d, t, ha, hi, hd, ⟨y, hy⟩⟩ :=
    local_frame f R x (U.isOpen.isClosed_singleton_of_mem_compl dim hu hx)
  have : IsNoetherian D := isNoetherian_of_locallyOfFiniteType (d ≫ f)
  have : SmoothOfRelativeDimension 1 (d ≫ f) :=
    smoothOfRelativeDimension_comp (n := 0) (m := 1) d f
  have dimD : topologicalKrullDim D ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (d ≫ f) 1
  let V := d ⁻¹ᵁ U
  have : Nonempty V := nonempty_preimage d hu
  let v := V.ι ≫ d
  have : Etale v := inferInstanceAs (Etale (V.ι ≫ d))
  have : SmoothOfRelativeDimension 1 (v ≫ f) :=
    smoothOfRelativeDimension_comp (n := 0) (m := 1) v f
  have : IsSeparated (v ≫ f) := by
    change IsSeparated ((V.ι ≫ d) ≫ f)
    rw [Category.assoc]
    infer_instance
  have : CompactSpace V := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (V : Set D))
  have : IsCurve (v ≫ f) := {
    krullDim_le_one := by exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (v ≫ f) 1 }
  let i : Over.mk v ⟶ Over.mk U.ι := Over.homMk (d ∣_ U) (morphismRestrict_ι _ _)
  let j : Over.mk v ⟶ Over.mk d := Over.homMk V.ι rfl
  obtain ⟨a, he, _⟩ := R.simplyTransitive (i ≫ s) (j ≫ t)
  obtain ⟨hH, hG, hK⟩ := ht _ (generic_image v ho)
  obtain ⟨W, g, hw, hg⟩ := lift_point_on_open (v ≫ f) q hq v hH hG hK a
  obtain ⟨T, hT, hTW⟩ := shrink dimD V W hw
  let w := W.ι ≫ V.ι
  have hsub : Set.range w ⊆ Set.range T.ι := by
    rw [Scheme.Opens.range_ι, show Set.range w = _ from hTW.symm]
    exact Set.inter_subset_left
  let l := IsOpenImmersion.lift T.ι w hsub
  have hl : l ≫ T.ι = w := IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (l ≫ T.ι) := by rw [hl]; infer_instance
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l T.ι
  have hcover : (T.ι ≫ d) ⁻¹' Set.range U.ι = Set.range l := by
    rw [Scheme.Opens.range_ι]
    ext z
    change T.ι z ∈ (V : Set D) ↔ z ∈ Set.range l
    constructor
    · intro hz
      obtain ⟨a', ha'⟩ := hTW.le ⟨z.property, hz⟩
      exact ⟨a', T.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hl]; exact ha')⟩
    · rintro ⟨a', rfl⟩
      rw [← Scheme.Hom.comp_apply, hl]
      exact (W.ι a').property
  let m : Over.mk (W.ι ≫ v) ⟶ Over.mk v := Over.homMk W.ι rfl
  let n : Over.mk (T.ι ≫ d) ⟶ Over.mk d := Over.homMk T.ι rfl
  let r : Over.mk (W.ι ≫ v) ⟶ Over.mk (T.ι ≫ d) :=
    Over.homMk l (by
      change l ≫ T.ι ≫ d = W.ι ≫ V.ι ≫ d
      rw [← Category.assoc, hl]
      exact Category.assoc _ _ _)
  have hr : r ≫ n = m ≫ j := Over.OverMorphism.ext hl
  have he' : r ≫ n ≫ t = (g ≫ q.hom.hom) • ((m ≫ i) ≫ s) := by
    change g ≫ q.hom.hom = m ≫ a at hg
    rw [← Category.assoc r n t, hr, Category.assoc m j t, ← he, ModObj.comp_smul, hg,
      Category.assoc m i s]
  have hyT : y ∈ T := hT (show d y ∉ U by rwa [hy])
  exact ⟨⟨Over.mk (T.ι ≫ d), Over.mk (W.ι ≫ v), m ≫ i, r,
    inferInstanceAs (Etale (T.ι ≫ d)), inferInstanceAs (IsOpenImmersion l), hcover,
    n ≫ t, g, he'⟩, ⟨⟨y, hyT⟩, hy⟩⟩

omit [IsSeparated f] in
include f hq ho ht in
/-- On a smooth proper geometrically connected curve over an algebraically closed
field, torsors lift through a surjective map of smooth affine groups when its
source, target and kernel are tori over a nonempty open. -/
theorem lift [IsProper f] [GeometricallyConnected f] [Smooth H.X.hom] [IsAffineHom H.X.hom] :
    ∃ P : FppfTorsor H, Nonempty (Along q P R) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have : IsIntegral S := Langlands.AlgebraicGeometry.isIntegral_of_smooth_geometricallyConnected f
  have : IsNoetherian S := isNoetherian_of_locallyOfFiniteType f
  have dim : topologicalKrullDim S ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension f 1
  have : IsCurve f := { krullDim_le_one := dim }
  have : Nonempty O := ho.to_subtype
  have hη : Set.range S.fromSpecFunctionField ⊆ (O : Set S) := by
    rintro _ ⟨x, rfl⟩
    exact Scheme.top_le_preimage_fromSpecFunctionField O (show x ∈ (⊤ : (Spec S.functionField).Opens) from trivial)
  obtain ⟨U, hu, ⟨s⟩⟩ := FppfTorsor.exists_section_on_open f (ht _ hη).2.1 R
  have hfin := U.isOpen.finite_compl_of_topologicalKrullDim_le_one dim hu
  have : IsOpenImmersion (Over.mk U.ι).hom := inferInstanceAs (IsOpenImmersion U.ι)
  refine of_charts (s := s) f _ hfin (by rw [compl_compl]; exact Scheme.Opens.range_ι U) ?_
  intro x
  obtain ⟨C, hx⟩ := local_chart f R q hq ho ht U hu s x x.property
  let z := pointOfClosedPoint f x (U.isOpen.isClosed_singleton_of_mem_compl dim hu x.property)
  have hz (p) : z p = x.val := pointOfClosedPoint_apply _ _ _ p
  obtain ⟨a, ha⟩ := exists_lift_of_mem_range C.D.hom z (by rw [hz]; exact hx)
  exact ⟨C, a, by rw [← Category.assoc, ha]; exact pointOfClosedPoint_comp _ _ _, by rw [ha]; exact hz⟩

end Langlands.Ngo.Hitchin.CurveTorsorLifting
