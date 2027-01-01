import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusGeometry
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapIndependence
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.CentralIsogeny.RootDatumHomConstruction
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Rational.RootSmoothQuotientProduct
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity
import Langlands.GroupScheme.ZExtension
import Langlands.Stabilization.Elliptic.DualModel

/-! # Roots and normalizers for the torus square of a z-extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Global.ZDual

section Geometry

variable {k : Type} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ H} {q : G ⟶ H} {t : T ⟶ U}

theorem torus_section (hU : IsSplitTorus U.toGrp)
    (f : cocharacterLattice T →ₗ[ℤ] cocharacterLattice U)
    (ht : ∀ ν, f ν = ν ≫ t) (hf : Function.Surjective f) :
    ∃ u : U ⟶ T, u ≫ t = 𝟙 U := by
  have := hU.free_finite_cocharacterLattice.1
  obtain ⟨l, hl⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨u, hu⟩ := hU.exists_hom_of_cocharacterMap l
  refine ⟨u, hU.hom_ext_of_cocharacters_over_field ?_⟩
  intro ν
  rw [← Category.assoc, hu, ← ht, Category.comp_id]
  exact LinearMap.congr_fun hl ν

/-- A smooth central quotient preserves the root spaces away from weight
zero. Character pullback and compatible reflections then match the coroots. -/
theorem coroot_bijOn [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [Smooth G.X.hom] [Smooth H.X.hom]
    (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)
    (hj : IsClosedSubgroup j) (hq : Smooth q.hom.hom.left)
    (hc : IsCentral (kernelι q)) (hsq : i ≫ q = CommGroupScheme.groupHom t ≫ j)
    (u : U ⟶ T) (hu : u ≫ t = 𝟙 U)
    {I J : Type} {P : RootDatum I (characterLattice T) (cocharacterLattice T)}
    {Q : RootDatum J (characterLattice U) (cocharacterLattice U)}
    (hP : IsRootDatumOf i P) (hQ : IsRootDatumOf j Q) :
    Set.BijOn (fun ν : cocharacterLattice T => ν ≫ t) (Set.range P.coroot) (Set.range Q.coroot) := by
  have hr : roots (i ≫ q) = roots i :=
    Set.Subset.antisymm (RelativeRoot.SmoothQuotient.relativeRoots_comp_subset i hT q hq)
      (roots_subset_comp_of_central_kernel q hc i hT)
  have hinj : Function.Injective (fun α : characterLattice U => t ≫ α) := by
    intro α β h
    simpa only [← Category.assoc, hu, Category.id_comp] using
      congrArg (fun f => u ≫ f) h
  have hb := roots_bijOn_of_comp_eq hT hU t i j q hsq hinj hr
  rw [← hP.2.1, ← hQ.2.1] at hb
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Finite (weylImage j) := splitTorusWeylImageFinite k H U hU j hj
  have : Epi (CommGroupScheme.groupHom t) := by
    constructor
    intro V f g h
    have hs : CommGroupScheme.groupHom u ≫ CommGroupScheme.groupHom t = 𝟙 _ := by
      change CommGroupScheme.groupHom (u ≫ t) = _
      rw [hu]
      rfl
    simpa only [← Category.assoc, hs, Category.id_comp] using
      congrArg (fun l => CommGroupScheme.groupHom u ≫ l) h
  let e := RootDatumHom.rootIndexEquivOfPullback P Q t hb
  have he (x : J) : P.coroot (e x) ≫ t = Q.coroot x :=
    hP.coroot_comp_of_finite_weylImage i j q t hsq hQ hT
      (RootDatumHom.rootIndexEquivOfPullback_root P Q t hb x).symm
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, (he y).symm⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    obtain ⟨x', rfl⟩ := e.surjective x
    obtain ⟨y', rfl⟩ := e.surjective y
    change P.coroot (e x') ≫ t = P.coroot (e y') ≫ t at h
    rw [he, he] at h
    rw [Q.coroot.injective h]
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨e x, rfl⟩, he x⟩

theorem descends_normalizer_hom (hsq : i ≫ q = CommGroupScheme.groupHom t ≫ j)
    (u : U ⟶ T) (hu : u ≫ t = 𝟙 U)
    {n : rationalPoints G} {e : T ≅ T} (hn : IsNormalizingPoint i n e) :
    CommGroupScheme.groupHom (u ≫ e.hom ≫ t) ≫ j =
      j ≫ (H.innerIso (n ≫ q.hom.hom)).hom := by
  have hs : CommGroupScheme.groupHom u ≫ CommGroupScheme.groupHom t = 𝟙 _ := by
    change CommGroupScheme.groupHom (u ≫ t) = _
    rw [hu]
    rfl
  change (CommGroupScheme.groupHom u ≫ CommGroupScheme.groupHom e.hom ≫
    CommGroupScheme.groupHom t) ≫ j = _
  unfold IsNormalizingPoint at hn
  rw [Category.assoc, Category.assoc, ← hsq, ← Category.assoc (CommGroupScheme.groupHom e.hom),
    ← hn, Category.assoc i, innerIso_hom_comp, ← Category.assoc i, hsq,
    Category.assoc (CommGroupScheme.groupHom t), ← Category.assoc, hs, Category.id_comp]

/-- A normalizer element descends along a split epimorphism of tori. The
induced automorphism of the quotient torus is independent of the section. -/
theorem descends_normalizer (hj : IsClosedSubgroup j)
    (hsq : i ≫ q = CommGroupScheme.groupHom t ≫ j)
    (u : U ⟶ T) (hu : u ≫ t = 𝟙 U)
    {n : rationalPoints G} {e : T ≅ T} (hn : IsNormalizingPoint i n e) :
    ∃ e' : U ≅ U, IsNormalizingPoint j (n ≫ q.hom.hom) e' ∧ e.hom ≫ t = t ≫ e'.hom := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have hj' : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
  have key {X : CommGroupScheme (Spec (CommRingCat.of k))} {a b : X ⟶ U}
      (h : CommGroupScheme.groupHom a ≫ j = CommGroupScheme.groupHom b ≫ j) : a = b :=
    Additive.toMul.injective (hj'.hom_ext h)
  have fwd := descends_normalizer_hom hsq u hu hn
  have bwd := descends_normalizer_hom hsq u hu hn.inv
  rw [GrpObj.inv_comp] at bwd
  have inv {f g : U ⟶ U} {x : rationalPoints H}
      (hf : CommGroupScheme.groupHom f ≫ j = j ≫ (H.innerIso x).hom)
      (hg : CommGroupScheme.groupHom g ≫ j = j ≫ (H.innerIso x⁻¹).hom) : f ≫ g = 𝟙 U := by
    apply key
    change (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g) ≫ j = 𝟙 _ ≫ j
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, innerIso_inv_hom,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  refine ⟨⟨_, _, inv fwd bwd, inv bwd (by rw [inv_inv]; exact fwd)⟩, fwd.symm, ?_⟩
  apply key
  change (CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom t) ≫ j =
    (CommGroupScheme.groupHom t ≫ CommGroupScheme.groupHom (u ≫ e.hom ≫ t)) ≫ j
  unfold IsNormalizingPoint at hn
  rw [Category.assoc, ← hsq, ← Category.assoc, ← hn, Category.assoc, innerIso_hom_comp,
    ← Category.assoc i, hsq, Category.assoc, Category.assoc, fwd]

end Geometry

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L L₁ : MatrixLGroup (Field.absoluteGaloisGroup F)}

local notation "K" => AlgebraicClosure F
local notation "bc" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F K)

theorem projection_geometry (z : ZExtension G) :
    Smooth ((B).map z.p).hom.hom.left ∧ IsCentral (kernelι ((B).map z.p)) := by
  have hZ := z.isZExtension
  have := hZ.source_reductive.isAffineHom
  have := hZ.target_reductive.isAffineHom
  have : QuasiCompact (z.p.hom.hom.left ≫ G.X.hom) := by rw [z.p.hom.hom.w]; infer_instance
  have : QuasiCompact z.p.hom.hom.left := QuasiCompact.of_comp _ G.X.hom
  have : Mono z.i.hom.hom.left := hZ.closed.mono
  have hrep : (SubgroupFunctor.range z.i).IsRepresentedBy z.i := ⟨Over.mono_of_mono_left _, rfl⟩
  have hsm := hZ.quotient.smooth_of_smooth_kernel hrep hZ.induced.isTorus.smooth
  have hc : IsCentral (kernelι z.p) := by
    rw [isCentral_iff_range_le_center, hZ.quotient.2.2.2, ← isCentral_iff_range_le_center]
    exact hZ.central
  refine ⟨MorphismProperty.overPullbackMap (P := @Smooth) bc z.p.hom.hom hsm, ?_⟩
  have h := (hc.baseChange bc).comp (kernelBaseChangeIso bc z.p).inv
  simpa only [kernelBaseChangeIso_inv_ι] using h

variable [PerfectField F]

/-- Realize a dual normalizer action by a geometric conjugator using the
integral weights of the matrix representation. -/
theorem geometric_normalizer (M : DualModel F G L) (a : Choice F G)
    (x : ComplexGL L.n) (hx : x ∈ L.dual)
    (hn : x ∈ Subgroup.normalizer ((M.embed a).range : Set _)) :
    ∃ (n : rationalPoints ((B).obj G)) (e : (C).obj a.torus ≅ (C).obj a.torus),
      a.IsConjugationComparison K a n e ∧
      ∀ z, x * M.embed a z * x⁻¹ = M.embed a (dualPullback a a e.hom z) := by
  obtain ⟨hj, -, ⟨p, w, hp⟩, -⟩ := M.isDual a
  obtain ⟨l, hl⟩ := DualRealization.exists_latticeEquiv_of_conj (M.embed a) (M.embed a)
    hj hj p p w w hp hp x hn
  obtain ⟨e, he⟩ := DualRealization.exists_iso_of_cocharacterEquiv
    (a.geometric_isSplitTorus K) (a.geometric_isSplitTorus K) l.symm
  have heq (z : TorusDualPoints a) :
      x * M.embed a z * x⁻¹ = M.embed a (dualPullback a a e.hom z) := by
    have hz : (dualPullback a a e.hom z).comp l.toAddMonoidHom.toMultiplicative = z := by
      refine MonoidHom.ext fun ν => ?_
      change z (ofAdd (l ν.toAdd ≫ e.hom)) = z ν
      rw [he, AddEquiv.symm_apply_apply]
      rfl
    have h := hl (dualPullback a a e.hom z)
    rw [hz] at h
    exact h
  obtain ⟨n, hn'⟩ := (M.compare a a e).mpr ⟨x, hx, heq⟩
  exact ⟨n, e, hn', heq⟩

variable (z : ZExtension G) (M : DualModel F G L) (M₁ : DualModel F z.H L₁)
    (a : Choice F z.H) (b : Choice F G) (r : a.torus ⟶ b.torus)
    (hr : a.inclusion ≫ z.p = CommGroupScheme.groupHom r ≫ b.inclusion)

omit [PerfectField F] in
include hr in
theorem geometric_square : a.IsTorusFactorization K b z.p ((C).map r) := by
  change (B).map a.inclusion ≫ (B).map z.p =
    (B).map (CommGroupScheme.groupHom r) ≫ (B).map b.inclusion
  rw [← Functor.map_comp, ← Functor.map_comp, hr]

include hr in
theorem torus_surjective :
    Function.Surjective (a.torusLatticeMap b K ((C).map r)) :=
  CentralTorus.torusLatticeMap_surjective (b := a) (c := b) (e' := r) K
    z.isZExtension.source_reductive z.isZExtension.target_reductive
    z.isZExtension.induced.isTorus z.isZExtension.quotient z.isZExtension.closed
    z.isZExtension.central hr

include hr in
theorem geometric_section :
    ∃ u : (C).obj b.torus ⟶ (C).obj a.torus, u ≫ (C).map r = 𝟙 _ :=
  torus_section (b.geometric_isSplitTorus K) _ (fun _ => rfl) (torus_surjective z a b r hr)

include hr in
theorem dual_roots_bijOn :
    Set.BijOn (a.torusLatticeMap b K ((C).map r))
      {ν | IsDualRoot a L₁ (M₁.embed a) ν} {ν | IsDualRoot b L (M.embed b) ν} := by
  obtain ⟨hH, I, hI, P, hP, -, heP⟩ := (M₁.isDual a).2.2.2.2.1
  obtain ⟨hG, J, hJ, Q, hQ, -, heQ⟩ := (M.isDual b).2.2.2.2.1
  have := hH.isAffineHom
  have := hG.isAffineHom
  have := hH.smooth
  have := hG.smooth
  obtain ⟨u, hu⟩ := geometric_section z a b r hr
  obtain ⟨hsm, hc⟩ := projection_geometry z
  rw [← heP, ← heQ]
  exact coroot_bijOn (a.geometric_isSplitTorus K) (b.geometric_isSplitTorus K)
    (b.geometric_isMaximalTorus K).2.1 hsm hc (geometric_square z a b r hr) u hu hP hQ

set_option maxHeartbeats 1200000 in
include hr in
private theorem descend_comparison (n : rationalPoints ((B).obj z.H))
    (e : (C).obj a.torus ≅ (C).obj a.torus) (hn : a.IsConjugationComparison K a n e) :
    ∃ e' : (C).obj b.torus ≅ (C).obj b.torus,
      b.IsConjugationComparison K b (n ≫ ((B).map z.p).hom.hom) e' ∧
        e.hom ≫ (C).map r = (C).map r ≫ e'.hom := by
  obtain ⟨u, hu⟩ := geometric_section z a b r hr
  exact descends_normalizer (k := K) (G := (B).obj z.H) (H := (B).obj G)
    (T := (C).obj a.torus) (U := (C).obj b.torus) (i := (B).map a.inclusion)
    (j := (B).map b.inclusion) (q := (B).map z.p) (t := (C).map r) (n := n) (e := e)
    (b.geometric_isMaximalTorus K).2.1 (geometric_square z a b r hr) u hu hn

include hr in
theorem dual_normalizers (x : ComplexGL L₁.n) (hx : x ∈ L₁.dual)
    (hn : x ∈ Subgroup.normalizer ((M₁.embed a).range : Set _)) :
    ∃ y ∈ L.dual, ∀ v, ∃ v', y * M.embed b v * y⁻¹ = M.embed b v' ∧
      x * M₁.embed a (dualPullback a b ((C).map r) v) * x⁻¹ =
        M₁.embed a (dualPullback a b ((C).map r) v') := by
  obtain ⟨n, e, hn', he⟩ := geometric_normalizer M₁ a x hx hn
  obtain ⟨e', hn'', he'⟩ := descend_comparison z a b r hr n e hn'
  obtain ⟨y, hy, hy'⟩ := (M.compare b b e').mp ⟨n ≫ ((B).map z.p).hom.hom, hn''⟩
  refine ⟨y, hy, fun v => ⟨dualPullback b b e'.hom v, hy' v, ?_⟩⟩
  rw [he]
  apply congrArg (M₁.embed a)
  refine MonoidHom.ext fun ν => ?_
  change v (ofAdd ((ν.toAdd ≫ e.hom) ≫ (C).map r)) =
    v (ofAdd ((ν.toAdd ≫ (C).map r) ≫ e'.hom))
  rw [Category.assoc, he', Category.assoc]

end Langlands.Endoscopy.Global.ZDual
