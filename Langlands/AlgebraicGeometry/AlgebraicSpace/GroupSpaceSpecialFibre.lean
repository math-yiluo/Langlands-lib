import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupSpaceTranslation
import Langlands.AlgebraicGeometry.AlgebraicSpace.ProperSchemeCover.SchematicOpenNear
import Langlands.AlgebraicGeometry.ClosedRationalPoints
import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.AlgebraicGeometry.PointTopology.HenselianSmoothPointLifting
import Langlands.AlgebraicGeometry.SmoothDvrFibreGenericPoints

/-! # Scheme charts along the closed fibre of a smooth group space over a DVR -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace
open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

open ProperSchemeCover GroupSpaceTranslation

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)]

local notation "κ" => IsLocalRing.ResidueField R
local notation "S" => Spec (CommRingCat.of R)
local notation "s" => Spec.algebraMap R κ
local notation "s₀" => IsLocalRing.closedPoint R

/-- Every atlas point above the closed point has a lift to an open scheme
chart. The atlas is affine and smooth over the Henselian DVR. -/
theorem exists_scheme_chart_at_specialFibre_point
    (X : AlgebraicSpace S) (hsep : IsSeparated X)
    {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}} (α : G ⋙ forget GrpCat.{u + 1} ≅ X.presheaf)
    (W : Over S) [IsAffine W.left] [Smooth W.hom]
    (a : (schemeYoneda S).obj W ⟶ X.presheaf) (ha : IsEtale a) (hs : IsSurjective a) :
    ∀ x : W.left, W.hom x = s₀ →
      ∃ (V D : Over S) (b : (schemeYoneda S).obj V ⟶ X.presheaf)
        (j : D ⟶ W) (c : D ⟶ V) (d : D.left),
        IsOpenImmersion b ∧ (schemeYoneda S).map j ≫ a = (schemeYoneda S).map c ≫ b ∧
        j.left d = x := by
  let Y := schemeYoneda S
  let E := W.hom.fiber s₀
  let i : E ⟶ W.left := W.hom.fiberι s₀
  let e := closedPointResidueSpecIso R
  let Ek : Over (Spec (CommRingCat.of κ)) :=
    Over.mk (W.hom.fiberToSpecResidueField s₀ ≫ e.inv)
  have hei : i ≫ W.hom = Ek.hom ≫ s := by
    change W.hom.fiberι s₀ ≫ W.hom =
      (W.hom.fiberToSpecResidueField s₀ ≫ e.inv) ≫ s
    rw [Category.assoc, ← closedPointResidueSpecIso_hom_fromSpecResidueField,
      Iso.inv_hom_id_assoc, Scheme.Hom.fiber_fac]
  have : Smooth (W.hom.fiberToSpecResidueField s₀) :=
    inferInstanceAs (Smooth (pullback.snd W.hom (Scheme.fromSpecResidueField S s₀)))
  have : Smooth Ek.hom := inferInstanceAs (Smooth (W.hom.fiberToSpecResidueField s₀ ≫ e.inv))
  let Tκ : Over S := Over.mk s
  let k₀ : Tκ.left := IsLocalRing.closedPoint κ
  have hsk : s k₀ = s₀ := by
    rw [← closedPointResidueSpecIso_hom_fromSpecResidueField, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  obtain ⟨w, hw⟩ := exists_atlas_point_above α a ha hs (T := Tκ) k₀
  let z : E := (W.hom.fiberHomeo s₀).symm ⟨w, hw.trans hsk⟩
  let C : irreducibleComponents E :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  let η := genericPoints.ofComponent C
  have hηf : i η.1 ∈ fibreGenericPoints W.hom := Set.mem_iUnion.mpr ⟨s₀, η.1, η.2, rfl⟩
  have : Ring.KrullDimLE 1 (W.left.presheaf.stalk (i η.1)) := Ring.krullDimLE_iff.mpr
    (SmoothDvrFibreGenericPoints.ringKrullDim_stalk_le_one R W.left W.hom _ hηf)
  obtain ⟨V, P, b, hηV, hb, c, hc⟩ :=
    affineAtlasSchematicOpenInCodimensionOne R X W a hsep ha hs (i η.1)
  let toAtlas (q : baseTest (Spec (CommRingCat.of κ)) ⟶ Ek) : Tκ ⟶ W :=
    Over.homMk (q.left ≫ i) (by
      rw [Category.assoc, hei, ← Category.assoc, Over.w q]
      exact Category.id_comp s)
  have lift (q : Tκ ⟶ W) : ∃ qR : baseTest S ⟶ W, toBaseTest Tκ ≫ qR = q := by
    obtain ⟨u, hu, huκ⟩ := PointTopology.exists_smooth_lift_of_residue_point
      (IsLocalRing.residue_surjective (R := R)) W.hom (𝟙 S) q.left
        (by
          change q.left ≫ W.hom = s ≫ 𝟙 S
          exact (Over.w q).trans (Category.comp_id s).symm)
    exact ⟨Over.homMk u hu, Over.OverMorphism.ext huκ⟩
  obtain ⟨p, hpV⟩ := ClosedRationalPoints.exists_rationalPoint_mem
    (X := Ek) (i ⁻¹ᵁ V) ⟨η.1, hηV⟩
  obtain ⟨pR, hpR⟩ := lift (toAtlas p)
  obtain ⟨pV, hp⟩ := exists_lift_openImmersion (openOverι W V) (toAtlas p) (by
    rintro _ ⟨x, rfl⟩
    have hx : x = k₀ := @Subsingleton.elim (PrimeSpectrum κ) inferInstance _ _
    rw [hx]
    change i (p.left (IsLocalRing.closedPoint κ)) ∈ V at hpV
    change i (p.left (IsLocalRing.closedPoint κ)) ∈ Set.range V.ι
    rwa [Scheme.Opens.range_ι])
  let v : Tκ ⟶ P := pV ≫ c
  have hv : Y.map v ≫ b = Y.map (toBaseTest Tκ ≫ pR) ≫ a := by
    change Y.map (pV ≫ c) ≫ b = Y.map (toBaseTest Tκ ≫ pR) ≫ a
    rw [Functor.map_comp_assoc, hc, ← Functor.map_comp_assoc, hp, hpR]
  let I := {b' : Y.obj P ⟶ X.presheaf // IsOpenImmersion b'}
  let chartRange (b' : I) : W.left.Opens :=
    letI : _root_.AlgebraicGeometry.IsOpenImmersion (b'.property.rep.snd a).left :=
      b'.property.property_snd a
    (b'.property.rep.snd a).left.opensRange
  let U : W.left.Opens := ⨆ b' : I, chartRange b'
  have hclosed (y : E) (hy : IsClosed ({y} : Set E)) : i y ∈ U := by
    obtain ⟨q, hq⟩ := ClosedRationalPoints.exists_rationalPoint_of_isClosed (X := Ek) y hy
    obtain ⟨qR, hqR⟩ := lift (toAtlas q)
    obtain ⟨b', hb', hbq⟩ := exists_translated_chart α a b hb pR qR v hv
    rw [hqR] at hbq
    let l := hb'.rep.lift' v (toAtlas q) hbq
    have hl : l ≫ hb'.rep.snd a = toAtlas q :=
      Functor.relativelyRepresentable.lift'_snd _ _ _ _
    refine Opens.mem_iSup.mpr ⟨⟨b', hb'⟩, l.left k₀, ?_⟩
    change (l ≫ hb'.rep.snd a).left k₀ = i y
    rw [hl]
    change i (q.left k₀) = i y
    rw [hq]
  have hE (y : E) : i y ∈ U := by
    have : JacobsonSpace E := LocallyOfFiniteType.jacobsonSpace Ek.hom
    by_contra hy
    let Z : Set E := (i ⁻¹' (U : Set W.left))ᶜ
    have hZ : IsClosed Z := (U.isOpen.preimage i.continuous).isClosed_compl
    obtain ⟨z', hz', hc'⟩ := nonempty_inter_closedPoints
      (show Z.Nonempty from ⟨y, hy⟩) hZ.isLocallyClosed
    exact hz' (hclosed z' hc')
  intro x hx
  let y : E := (W.hom.fiberHomeo s₀).symm ⟨x, hx⟩
  have hiy : i y = x := W.hom.fiberι_fiberHomeo_symm s₀ ⟨x, hx⟩
  have hxU : x ∈ U := hiy ▸ hE y
  obtain ⟨⟨b', hb'⟩, d, hd⟩ := Opens.mem_iSup.mp hxU
  refine ⟨P, hb'.rep.pullback a, b', hb'.rep.snd a, hb'.rep.fst' a, d, hb', ?_, hd⟩
  exact (hb'.rep.isPullback' a).w.symm

end Langlands.AlgebraicGeometry.AlgebraicSpace
