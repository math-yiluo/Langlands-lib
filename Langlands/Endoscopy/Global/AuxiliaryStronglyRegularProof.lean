import Langlands.Endoscopy.Global.SetupChange
import Langlands.Stabilization.Geometric.Descent.RationalClasses
import Langlands.Stabilization.Geometric.Descent.SemisimpleLift
import Langlands.Stabilization.Geometric.Descent.StronglyRegularTorusLift
import Langlands.GroupScheme.Absolute.WeylRegularCentralizer
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapIndependence
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.Rational.GeometricPointHom
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Reductive.FieldExtensionProof

/-! # Strong regularity in the auxiliary group over a strongly `G`-regular point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic

set_option autoImplicit false

universe u

namespace Langlands.Endoscopy.Global

/-- Conjugation by a point of a commutative subgroup is trivial on that subgroup. -/
theorem comp_innerIso_hom_of_torusPoint {X : Scheme.{u}} {G : GroupScheme X}
    {T : CommGroupScheme X} (j : T.toGrp ⟶ G) (s : Over.mk (𝟙 X) ⟶ T.toGrp.X) :
    j ≫ (G.innerIso (s ≫ j.hom.hom)).hom = j := by
  have h : (innerIso T.toGrp s).hom = 𝟙 T.toGrp := by
    apply hom_ext_points
    intro U x
    rw [comp_innerIso_hom, mul_comm (constantPoint T.toGrp s U) x, mul_assoc,
      mul_inv_cancel, mul_one]
    rfl
  rw [comp_innerIso_hom_comp, h, Category.id_comp]

/-- A point of a torus `T ⊆ G` normalizes `T` only through the identity automorphism. -/
theorem eq_refl_of_isNormalizingPoint_torusPoint {X : Scheme.{u}} {G : GroupScheme X}
    {T : CommGroupScheme X} (j : T.toGrp ⟶ G) [Mono j.hom.hom]
    (s : Over.mk (𝟙 X) ⟶ T.toGrp.X) (σ : T ≅ T)
    (h : IsNormalizingPoint j (s ≫ j.hom.hom) σ) : σ = Iso.refl T := by
  rw [IsNormalizingPoint, comp_innerIso_hom_of_torusPoint] at h
  have h2 : CommGroupScheme.groupHom σ.hom = 𝟙 T.toGrp := by
    apply Grp.hom_ext
    rw [← cancel_mono j.hom.hom]
    have h3 := congrArg (fun f => f.hom.hom) h
    simp only [Grp.comp_hom_hom] at h3
    rw [← h3]
    rfl
  apply Iso.ext
  exact Additive.toMul.injective h2

/-- A point of a torus `T ⊆ G`, given by its image `g` in `G`, normalizes `T` only through the
identity automorphism. -/
theorem eq_refl_of_isNormalizingPoint_of_comp_eq {X : Scheme.{u}} {G : GroupScheme X}
    {T : CommGroupScheme X} (j : T.toGrp ⟶ G) (hj : Mono j.hom.hom)
    (g : Over.mk (𝟙 X) ⟶ G.X) (σ : T ≅ T) (h : IsNormalizingPoint j g σ)
    (s : Over.mk (𝟙 X) ⟶ T.toGrp.X) (hs : s ≫ j.hom.hom = g) : σ = Iso.refl T := by
  subst hs
  exact eq_refl_of_isNormalizingPoint_torusPoint j s σ h

/-- If `n` normalizes a commutative subgroup `T ⊆ G` through `σ` and commutes with the image of a
point `s` of `T`, then `σ` fixes `s`. -/
theorem comp_groupHom_eq_of_isNormalizingPoint {X : Scheme.{u}} {G : GroupScheme X}
    {T : CommGroupScheme X} (i : T.toGrp ⟶ G) (hi : Mono i.hom.hom)
    (n : Over.mk (𝟙 X) ⟶ G.X) (σ : T ≅ T) (hn : IsNormalizingPoint i n σ)
    (s : Over.mk (𝟙 X) ⟶ T.toGrp.X) (hc : Commute n (s ≫ i.hom.hom)) :
    s ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = s := by
  have h := congrArg (fun f => s ≫ f.hom.hom) hn
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h
  rw [comp_innerIso_hom, constantPoint_self, hc.eq, mul_inv_cancel_right] at h
  exact (cancel_mono _).mp h.symm

/-- If `n` normalizes a commutative subgroup `T ⊆ G` through `σ` and `σ` fixes a point `s` of
`T`, then `n` commutes with the image of `s`. -/
theorem commute_of_isNormalizingPoint {X : Scheme.{u}} {G : GroupScheme X}
    {T : CommGroupScheme X} (i : T.toGrp ⟶ G) (n : Over.mk (𝟙 X) ⟶ G.X) (σ : T ≅ T)
    (hn : IsNormalizingPoint i n σ) (s : Over.mk (𝟙 X) ⟶ T.toGrp.X)
    (hs : s ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = s) :
    Commute n (s ≫ i.hom.hom) := by
  have h := congrArg (fun f => s ≫ f.hom.hom) hn
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h
  rw [comp_innerIso_hom, constantPoint_self, hs] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- If an automorphism `σ` of `T₁` fixes a point `s`, then its transport `φ⁻¹ σ φ` along an
isomorphism `φ : T₁ ≅ T₂` fixes the image of `s` under `φ`. -/
theorem comp_groupHom_conj_eq {X : Scheme.{u}} {T₁ T₂ : CommGroupScheme X} (φ : T₁ ≅ T₂)
    (σ : T₁ ≅ T₁) (s : Over.mk (𝟙 X) ⟶ T₁.toGrp.X)
    (hs : s ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = s) :
    (s ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
      (CommGroupScheme.groupHom (φ.symm ≪≫ σ ≪≫ φ).hom).hom.hom =
      s ≫ (CommGroupScheme.groupHom φ.hom).hom.hom := by
  have hii : (CommGroupScheme.groupHom φ.hom).hom.hom ≫
      (CommGroupScheme.groupHom φ.inv).hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom]
    change (CommGroupScheme.groupHom (φ.hom ≫ φ.inv)).hom.hom = _
    rw [Iso.hom_inv_id]
    rfl
  change (s ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
    (CommGroupScheme.groupHom φ.inv ≫ CommGroupScheme.groupHom σ.hom ≫
      CommGroupScheme.groupHom φ.hom).hom.hom = _
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Category.assoc, reassoc_of% hii,
    ← Category.assoc, hs]

variable {F : Type} [Field F] [NumberField F]

local notation "𝔟" v:max => algebraBaseMap (AtPlace F v) (AlgebraicClosure (AtPlace F v))

namespace Realization

variable {S : Setting F} {D : S.Datum} {R : Realization D} {v : Place F}

/-- Over the algebraic closure of `F_v`, a point of `G*_v` commuting with a strongly regular
image `e(t)` lies in the target torus of `e`. -/
theorem AdmissibleTorus.mem_range_of_commute (e : R.AdmissibleTorus v)
    (t : rationalPoints e.source.torus.toGrp) (hs : S.StronglyRegularAt v (e.point t))
    (g : rationalPoints ((GroupScheme.baseChange (𝔟 v)).obj (S.localStar v).G))
    (hg : Commute g (baseChangeSectionHom (𝔟 v) (S.localStar v).G (e.point t))) :
    g ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (𝔟 v)).map e.target.inclusion)).carrier
      (Over.mk (𝟙 _)) := by
  have h1 : (S.localStar v).G.pointCentralizer (e.point t) ≤
      SubgroupFunctor.range e.target.inclusion := by
    have h := Descent.pointCentralizer_le_range_of_isTorus (S.localStar v).reductive
      e.target.inclusion e.target.isMaximal
      (rationalPoints.map (CommGroupScheme.groupHom e.iso.hom) t)
    rw [QuasiSplitAuxiliary.rationalPoints_map_map] at h
    exact h hs
  exact Descent.mem_range_baseChange_of_commute _ (e.point t) e.target.inclusion h1 g hg

set_option maxHeartbeats 400000 in
/-- The Weyl stabilizer of a point `t` of the source torus with strongly regular image `e(t)`
is trivial over the algebraic closure of `F_v`. -/
theorem AdmissibleTorus.eq_refl_of_isNormalizingPoint (e : R.AdmissibleTorus v)
    (t : rationalPoints e.source.torus.toGrp) (hs : S.StronglyRegularAt v (e.point t))
    (n : rationalPoints ((GroupScheme.baseChange (𝔟 v)).obj (R.localGroup v)))
    (σ : (CommGroupScheme.baseChange (𝔟 v)).obj e.source.torus ≅
      (CommGroupScheme.baseChange (𝔟 v)).obj e.source.torus)
    (hn : IsNormalizingPoint ((GroupScheme.baseChange (𝔟 v)).map e.source.inclusion) n σ)
    (hc : Commute n (rationalPoints.map ((GroupScheme.baseChange (𝔟 v)).map e.source.inclusion)
      (baseChangeSectionHom (𝔟 v) e.source.torus.toGrp t))) :
    σ = Iso.refl _ := by
  let φ := (CommGroupScheme.baseChange (𝔟 v)).mapIso e.iso
  let tE := baseChangeSectionHom (𝔟 v) e.source.torus.toGrp t
  have hia := e.source.geometric_isMaximalTorus (AlgebraicClosure (AtPlace F v))
  have hib := e.target.geometric_isMaximalTorus (AlgebraicClosure (AtPlace F v))
  -- `σ` fixes the point `t` over the algebraic closure.
  have hfix : tE ≫ (CommGroupScheme.groupHom σ.hom).hom.hom = tE :=
    comp_groupHom_eq_of_isNormalizingPoint _ hia.2.1.mono_overHom n σ hn tE hc
  -- Transport `σ` to the target torus through the dual models.
  obtain ⟨x', hx', hx'z⟩ := ((R.localDualModel v).compare e.source e.source σ).mp ⟨n, hn⟩
  obtain ⟨x, hx, hxz⟩ := e.admissible
  let σ'' := φ.symm ≪≫ σ ≪≫ φ
  have hpull : ∀ z, dualPullback e.source e.target ((CommGroupScheme.baseChange (𝔟 v)).map
      e.iso.hom) (dualPullback e.target e.target σ''.hom z) =
      dualPullback e.source e.source σ.hom (dualPullback e.source e.target
        ((CommGroupScheme.baseChange (𝔟 v)).map e.iso.hom) z) := by
    intro z
    apply MonoidHom.ext
    intro c
    change z (Multiplicative.ofAdd ((c.toAdd ≫ (CommGroupScheme.baseChange (𝔟 v)).map e.iso.hom) ≫
        ((CommGroupScheme.baseChange (𝔟 v)).map e.iso.inv ≫ σ.hom ≫
          (CommGroupScheme.baseChange (𝔟 v)).map e.iso.hom))) =
      z (Multiplicative.ofAdd ((c.toAdd ≫ σ.hom) ≫
        (CommGroupScheme.baseChange (𝔟 v)).map e.iso.hom))
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have hS : x * x' * x⁻¹ ∈
      (S.galoisL.weilPullback (S.G.localization v).closure.res.toMonoidHom).dual := by
    have hx'' : x' ∈ S.dual :=
      R.dual_le ((Langlands.Endoscopy.Data.dual_weilPullback _ _).le hx')
    have hmem : x * x' * x⁻¹ ∈ S.dual :=
      S.dual.mul_mem (S.dual.mul_mem hx hx'') (S.dual.inv_mem hx)
    exact (Langlands.Endoscopy.Data.dual_weilPullback _ _).ge (S.dual_eq_galois.le hmem)
  obtain ⟨g, hg⟩ := ((S.localDualModel v).compare e.target e.target σ'').mpr
    ⟨x * x' * x⁻¹, hS, fun z => by
      rw [← hxz z, ← hxz (dualPullback e.target e.target σ''.hom z), hpull, ← hx'z]
      group⟩
  -- The conjugator `g` commutes with the image of `e(t)` over the algebraic closure.
  have hγ : baseChangeSectionHom (𝔟 v) (S.localStar v).G (e.point t) =
      (tE ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
        ((GroupScheme.baseChange (𝔟 v)).map e.target.inclusion).hom.hom := by
    rw [AdmissibleTorus.point, rationalPoints.map_apply, baseChangeSectionHom_naturality,
      Functor.map_comp, Grp.comp_hom_hom]
    exact (Category.assoc _ _ _).symm
  have hσ'' : (tE ≫ (CommGroupScheme.groupHom φ.hom).hom.hom) ≫
      (CommGroupScheme.groupHom σ''.hom).hom.hom = tE ≫ (CommGroupScheme.groupHom φ.hom).hom.hom :=
    comp_groupHom_conj_eq φ σ tE hfix
  have hcomm : Commute g (baseChangeSectionHom (𝔟 v) (S.localStar v).G (e.point t)) := by
    rw [hγ]
    exact commute_of_isNormalizingPoint _ g σ'' hg _ hσ''
  -- Hence `g` lies in the target torus, and `σ` is trivial.
  obtain ⟨s, hs'⟩ := SubgroupFunctor.mem_range.mp (e.mem_range_of_commute t hs g hcomm)
  have h3 : σ'' = Iso.refl _ :=
    eq_refl_of_isNormalizingPoint_of_comp_eq _ hib.2.1.mono_overHom g σ'' hg s hs'
  apply Iso.ext
  have h4 : σ.hom = φ.hom ≫ σ''.hom ≫ φ.inv := by simp [σ'']
  rw [h4, h3]
  simp

/-- The centralizer in `G'_v` of a point `t` of the source torus with strongly regular image
`e(t)` is contained in the source torus, on every test scheme. -/
theorem AdmissibleTorus.pointCentralizer_le_range (e : R.AdmissibleTorus v)
    (t : rationalPoints e.source.torus.toGrp) (hs : S.StronglyRegularAt v (e.point t)) :
    (R.localGroup v).pointCentralizer (rationalPoints.map e.source.inclusion t) ≤
      SubgroupFunctor.range e.source.inclusion := by
  obtain ⟨h1, h2, h3⟩ := fieldExtension_fpqc (AtPlace F v) (AlgebraicClosure (AtPlace F v))
  have := h1
  have := h2
  have := h3
  have := e.source.isMaximal.2.1.mono_overHom
  rw [← SubgroupFunctor.baseChange_le_range_iff (𝔟 v) e.source.inclusion,
    pointCentralizer_baseChange, ← SubgroupFunctor.range_baseChangeHom,
    ← Descent.baseChangeSectionHom_eq_symm, rationalPoints.map_apply,
    baseChangeSectionHom_naturality]
  have hmax := e.source.geometric_isMaximalTorus (AlgebraicClosure (AtPlace F v))
  have hred : IsConnectedReductive ((GroupScheme.baseChange (𝔟 v)).obj (R.localGroup v)) :=
    connectedReductiveFieldExtensionStatement (AtPlace F v) (AlgebraicClosure (AtPlace F v)) _
      e.source.isCover.isConnectedReductive
  have hsplit := toriAreSplit_of_isSepClosed (AlgebraicClosure (AtPlace F v)) _ hmax.1
  have h := WeylRegularCentralizer.pointCentralizer_le_range hred _ hsplit hmax
    (baseChangeSectionHom (𝔟 v) e.source.torus.toGrp t)
    (fun n σ hn hc => e.eq_refl_of_isNormalizingPoint t hs n σ hn hc)
  exact h

end Realization

/-- A point of `G̃'(F_v)` over a strongly `G`-regular point is strongly regular in `G̃'_v`. -/
theorem Realization.Auxiliary.stronglyRegularStatement :
    Realization.Auxiliary.StronglyRegularStatement (F := F) := by
  intro S D R A v
  change ∀ y : ((A.H.localGroup v).component ((A.H.localization v).index A.index)).points,
    A.OverStronglyRegular v y →
      ((A.H.localGroup v).component ((A.H.localization v).index A.index)).StronglyRegular y
  intro y ⟨e, t, hy, hs⟩
  have hq := (A.extension.localExtension v).componentQuotient ((A.H.localization v).index A.index)
  obtain ⟨he, hloc⟩ := A.extension.localizes v A.index
  let ψ : ((A.base.localGroup v).component ((A.extension.localExtension v).index
      ((A.H.localization v).index A.index))).G ≅ R.localGroup v :=
    eqToIso (congrArg (fun k => ((A.base.localGroup v).component k).G) he) ≪≫
      ((A.base.localization v).component (A.extension.index A.index)).iso.symm ≪≫
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).mapIso
        (A.baseIso (A.extension.index A.index))
  have hψ : ((A.H.localization v).component A.index).iso.inv ≫
      (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
        (A.extension.map A.index ≫ (A.baseIso (A.extension.index A.index)).hom) =
      (A.extension.localExtension v).map ((A.H.localization v).index A.index) ≫ ψ.hom := by
    have h2 := (Iso.eq_inv_comp ((A.H.localization v).component A.index).iso).mpr hloc
    change _ = (A.extension.localExtension v).map ((A.H.localization v).index A.index) ≫
      eqToHom (congrArg (fun k => ((A.base.localGroup v).component k).G) he) ≫
        ((A.base.localization v).component (A.extension.index A.index)).iso.inv ≫
          (GroupScheme.baseChange (algebraBaseMap F (AtPlace F v))).map
            (A.baseIso (A.extension.index A.index)).hom
    rw [← Category.assoc ((A.extension.localExtension v).map _), h2, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  have hy' : rationalPoints.map e.source.inclusion t =
      rationalPoints.map ((A.extension.localExtension v).map
        ((A.H.localization v).index A.index) ≫ ψ.hom) y := by
    rw [hy]
    exact congrArg (fun f => rationalPoints.map f y) hψ
  have hc : (R.localGroup v).pointCentralizer (rationalPoints.map
      ((A.extension.localExtension v).map ((A.H.localization v).index A.index) ≫ ψ.hom) y) ≤
      SubgroupFunctor.range e.source.inclusion := by
    rw [← hy']
    exact e.pointCentralizer_le_range t hs
  show _ ∧ _
  refine ⟨((A.extension.localExtension v).semisimple_map_iff _ y).mp ?_,
    Descent.isTorus_fullCentralizer_of_centralQuotient hq ψ e.source.inclusion
      e.source.isMaximal.1 e.source.isMaximal.2.1 y hc⟩
  have hmy : rationalPoints.map ((A.extension.localExtension v).map
      ((A.H.localization v).index A.index)) y =
      rationalPoints.map (e.source.inclusion ≫ ψ.inv) t := by
    rw [← Realization.QuasiSplitAuxiliary.rationalPoints_map_map, hy',
      Realization.QuasiSplitAuxiliary.rationalPoints_map_map, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hmy]
  have hmax := e.source.geometric_isMaximalTorus (AlgebraicClosure (AtPlace F v))
  have hclosed : IsClosedSubgroup (e.source.inclusion ≫ ψ.inv) := by
    have : IsClosedImmersion e.source.inclusion.hom.hom.left := e.source.isMaximal.2.1
    have : IsClosedImmersion ψ.inv.hom.hom.left := IsClosedSubgroup.of_iso ψ.symm
    show IsClosedImmersion (e.source.inclusion.hom.hom.left ≫ ψ.inv.hom.hom.left)
    infer_instance
  apply Component.semisimple_of_inGeometricTorus
  refine ⟨(CommGroupScheme.baseChange (𝔟 v)).obj e.source.torus,
    (GroupScheme.baseChange (𝔟 v)).map (e.source.inclusion ≫ ψ.inv), hmax.1,
    hclosed.baseChange _, baseChangeSectionHom (𝔟 v) e.source.torus.toGrp t, ?_⟩
  show rationalPoints.map _ _ = baseChangeSectionHom _ _ _
  exact (baseChangeSectionHom_naturality _ _ t).symm

end Langlands.Endoscopy.Global
