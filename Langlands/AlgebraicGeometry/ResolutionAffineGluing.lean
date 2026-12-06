import Langlands.AlgebraicGeometry.ResolutionGluing

/-! # Gluing affine-local resolutions

Reduced smooth-locus resolutions on affine opens glue when their maps to the base
are compatible with restriction along inclusions of affine opens. The transition
maps are unique because they agree on the dense inverse image of the smooth locus.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]

set_option backward.isDefEq.respectTransparency false in
private theorem affineResolutionMap_unique {U V : X.affineOpens}
    (rU : SmoothLocusResolution (U.1.ι ≫ f)) (rV : SmoothLocusResolution (V.1.ι ≫ f))
    [IsReduced rU.source] (hUV : U ≤ V) {a b : rU.source ⟶ rV.source}
    (ha : a ≫ rV.hom = rU.hom ≫ X.homOfLE hUV)
    (hb : b ≫ rV.hom = rU.hom ≫ X.homOfLE hUV) : a = b := by
  let j : (U : Scheme) ⟶ (V : Scheme) := X.homOfLE hUV
  let B := (V.1.ι ≫ f).smoothLocus
  let A := rU.hom ⁻¹ᵁ j ⁻¹ᵁ B
  have hB : j ⁻¹ᵁ B = (U.1.ι ≫ f).smoothLocus := by
    dsimp only [B]
    rw [← V.1.ι.preimage_smoothLocus_eq f, ← Scheme.Hom.comp_preimage]
    change (X.homOfLE hUV ≫ V.1.ι) ⁻¹ᵁ f.smoothLocus = _
    rw [Scheme.homOfLE_ι, U.1.ι.preimage_smoothLocus_eq f]
  let : IsDominant A.ι := by
    constructor
    rw [DenseRange, Scheme.Opens.range_ι]
    dsimp only [A]
    rw [hB]
    exact rU.dense_preimage
  let : IsProper rV.hom := rV.proper
  let : IsIso (rV.hom ∣_ B) := rV.isIso_restrict
  apply ext_of_isDominant_of_isSeparated rV.hom (ha.trans hb.symm) A.ι
  let k : A.toScheme ⟶ B.toScheme := (rU.hom ∣_ j ⁻¹ᵁ B) ≫ (j ∣_ B)
  have hk : k ≫ B.ι = A.ι ≫ rU.hom ≫ j := by simp [k, A, morphismRestrict_ι]
  have hp := isPullback_morphismRestrict rV.hom B
  have agree (c : rU.source ⟶ rV.source) (hc : c ≫ rV.hom = rU.hom ≫ j) :
      A.ι ≫ c = k ≫ inv (rV.hom ∣_ B) ≫ (rV.hom ⁻¹ᵁ B).ι := by
    have hcomm : k ≫ B.ι = (A.ι ≫ c) ≫ rV.hom := by rw [hk, Category.assoc, hc]
    let l := hp.lift k (A.ι ≫ c) hcomm
    have hl : l = k ≫ inv (rV.hom ∣_ B) := by
      rw [← cancel_mono (rV.hom ∣_ B)]
      simp [l]
    calc
      A.ι ≫ c = l ≫ (rV.hom ⁻¹ᵁ B).ι := (hp.lift_snd _ _ _).symm
      _ = _ := by rw [hl, Category.assoc]
  exact (agree a ha).trans (agree b hb).symm

set_option backward.isDefEq.respectTransparency false in
/-- Glue reduced resolutions of the affine opens of `X`. For every inclusion of affine opens,
the smaller model must admit a map to the larger model making the square cartesian. -/
noncomputable def SmoothLocusResolution.ofAffineOpens
    (model : ∀ U : X.affineOpens, SmoothLocusResolution (U.1.ι ≫ f))
    (hReduced : ∀ U, IsReduced (model U).source)
    (hCompatible : ∀ {U V : X.affineOpens} (hUV : U ≤ V),
      ∃ (ι : (model U).source ⟶ (model V).source),
        IsPullback ι (model U).hom (model V).hom (X.homOfLE hUV)) :
    SmoothLocusResolution f := by
  let cover := X.directedAffineCover
  let baseDiagram := cover.functorOfLocallyDirected
  let transition {U V : cover.I₀} (i : U ⟶ V) :
      (model U).source ⟶ (model V).source := (hCompatible (leOfHom i)).choose
  have cartesian {U V : cover.I₀} (i : U ⟶ V) :
      IsPullback (transition i) (model U).hom (model V).hom (baseDiagram.map i) :=
    (hCompatible (leOfHom i)).choose_spec
  have overBase {U V : cover.I₀} (i : U ⟶ V) :
      transition i ≫ (model V).hom = (model U).hom ≫ baseDiagram.map i := (cartesian i).w
  have unique {U V : cover.I₀} (i : U ⟶ V) {a b : (model U).source ⟶ (model V).source}
      (ha : a ≫ (model V).hom = (model U).hom ≫ baseDiagram.map i)
      (hb : b ≫ (model V).hom = (model U).hom ≫ baseDiagram.map i) : a = b := by
    let := hReduced U
    exact affineResolutionMap_unique f (model U) (model V) (leOfHom i) ha hb
  let diagram : cover.I₀ ⥤ Scheme.{u} :=
    { obj := fun U ↦ (model U).source
      map := transition
      map_id := fun U ↦ unique (𝟙 U) (overBase (𝟙 U)) (by
        rw [baseDiagram.map_id U, Category.id_comp]
        exact (Category.comp_id (model U).hom).symm)
      map_comp := fun i j ↦ unique (i ≫ j) (overBase (i ≫ j)) (by
        rw [Category.assoc, overBase j, ← Category.assoc, overBase i, Category.assoc,
          Functor.map_comp]) }
  let data : Scheme.Cover.RelativeGluingData cover :=
    { functor := diagram
      natTrans := { app := fun U ↦ (model U).hom, naturality := fun _ _ i ↦ overBase i }
      equifibered := fun _ _ i ↦ cartesian i }
  exact SmoothLocusResolution.glue f data (fun U ↦ (model U).smooth)
    (fun U ↦ (model U).proper) (fun U ↦ (model U).isIso_restrict)
    (fun U ↦ (model U).dense_preimage)

end Langlands.AlgebraicGeometry
