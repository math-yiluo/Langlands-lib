import Langlands.GroupScheme.IntegralModel.FiniteTypeNeron
import Langlands.GroupScheme.IntegralModel.IntegralPointIsoCriterion
import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.AlgebraicGeometry.PointTopology.AffineBoundedTransport
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting
import Langlands.CommutativeAlgebra.HenselianSimpleRoots

/-! # The greatest bounded subgroup criterion on a geometric disc -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct nonZeroDivisors
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.IntegralModel
namespace NeronCriterion

section Sections
variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  {X Y : Over (Spec (CommRingCat.of R))}

/-- The induced generic section, also for a chart without a group law. -/
private def genericSection (x : RationalPoint R X) : RationalPoint K (ringBaseChange R K X) :=
  Over.homMk (pullback.lift (Spec.algebraMap R K ≫ x.left) (𝟙 _)
    (by simp [Category.assoc, x.w])) (pullback.lift_snd _ _ _)

private theorem genericSection_fst (x : RationalPoint R X) :
    (genericSection K x).left ≫ pullback.fst X.hom (Spec.algebraMap R K) =
      Spec.algebraMap R K ≫ x.left := pullback.lift_fst _ _ _

private theorem genericSection_comp (x : RationalPoint R X) (i : X ⟶ Y) :
    genericSection K (x ≫ i) = genericSection K x ≫ (Over.pullback (Spec.algebraMap R K)).map i := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [genericSection_fst]
    dsimp only [ringBaseChange]
    simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst]
    rw [← Category.assoc (genericSection K x).left, genericSection_fst, Category.assoc]
  · exact (Over.w _).trans (Over.w _).symm

private theorem eval_one_tmul [IsAffine X.left] (x : RationalPoint R X)
    (a : AffineCoordinateRing R X) :
    rationalPointAlgebraHom K (ringBaseChange R K X) (genericSection K x)
      (ringBaseChangeCoordinateAlgEquiv R K X (1 ⊗ₜ[R] a)) =
      algebraMap R K ((affineSchemePointEquiv R X R (rationalPointEquiv R X x)) a) := by
  have hx : affineSchemePointEquiv R X R (rationalPointEquiv R X x) a =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom (x.left.appTop a) := by
    have h : CommRingCat.ofHom
        (affineSchemePointEquiv R X R (rationalPointEquiv R X x)).toAlgHom.toRingHom =
          x.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
      apply Spec.map_injective
      rw [affineSchemePointEquiv_spec, rationalPointEquiv_left, Spec.map_comp,
        ← Scheme.isoSpec_Spec_hom, Scheme.isoSpec_hom_naturality]
    exact ConcreteCategory.congr_hom h a
  rw [hx, rationalPointAlgebraHom_apply_appTop, ringBaseChangeCoordinateAlgEquiv_one_tmul]
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (((pullback.fst X.hom (Spec.algebraMap R K)).appTop ≫ (genericSection K x).left.appTop) a) = _
  rw [← Scheme.Hom.comp_appTop, genericSection_fst, Scheme.Hom.comp_appTop]
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R K))) (x.left.appTop a)

variable [IsDomain R] [IsFractionRing R K] [IsAffine X.left]

/-- A single denominator works for evaluation on the entire chart. -/
private theorem chart_denominator (z : AffineCoordinateRing K (ringBaseChange R K X)) :
    ∃ s : R, s ≠ 0 ∧ ∀ x : RationalPoint R X,
      algebraMap R K s * rationalPointAlgebraHom K _ (genericSection K x) z ∈
        Set.range (algebraMap R K) := by
  let A := AffineCoordinateRing R X
  let e := ringBaseChangeCoordinateAlgEquiv R K X
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj (R⁰) (TensorProduct.mk R K A 1) (e.symm z)
  change (s : R) • e.symm z = 1 ⊗ₜ[R] a at hs
  refine ⟨s, nonZeroDivisors.ne_zero s.property, fun x => ?_⟩
  let v := rationalPointAlgebraHom K _ (genericSection K x)
  have h : algebraMap R K (s : R) • e.symm z = 1 ⊗ₜ[R] a := by
    rw [algebraMap_smul]
    exact hs
  refine ⟨_, (eval_one_tmul K x a).symm.trans ?_⟩
  change v (e (1 ⊗ₜ[R] a)) = _
  rw [← h, map_smul, map_smul, AlgEquiv.apply_symm_apply, smul_eq_mul]

/-- On a smooth affine chart, integral values detect an integral coordinate. -/
private theorem chart_integral [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [Smooth X.hom]
    (z : AffineCoordinateRing K (ringBaseChange R K X))
    (hz : ∀ x : RationalPoint R X,
      rationalPointAlgebraHom K _ (genericSection K x) z ∈ Set.range (algebraMap R K)) :
    ∃ a : AffineCoordinateRing R X,
      (pullback.fst X.hom (Spec.algebraMap R K)).appTop.hom a = z := by
  let A := AffineCoordinateRing R X
  have : Algebra.Smooth R A := smooth_affineCoordinateRing R X
  let e := ringBaseChangeCoordinateAlgEquiv R K X
  have ht : e.symm z ∈ Set.range (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) := by
    apply tensor_mem_range_of_integral_evaluations R K A
    intro σ
    let x := (rationalPointEquiv R X).symm
      ((affineSchemePointEquiv R X R).symm (AlgPoint.ofAlgHom σ))
    let v := rationalPointAlgebraHom K _ (genericSection K x)
    have hv : v.comp e.toAlgHom = AlgHom.liftEquiv R K A K ((Algebra.ofId R K).comp σ) := by
      apply (AlgHom.liftEquiv R K A K).symm.injective
      rw [Equiv.symm_apply_apply]
      ext a
      change v (e (1 ⊗ₜ[R] a)) = algebraMap R K (σ a)
      exact (eval_one_tmul K x a).trans (by simp only [x, Equiv.apply_symm_apply]; rfl)
    rw [← hv, AlgHom.comp_apply]
    change v (e (e.symm z)) ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact hz x
  obtain ⟨a, ha⟩ := ht
  refine ⟨a, ?_⟩
  rw [← ringBaseChangeCoordinateAlgEquiv_one_tmul]
  change 1 ⊗ₜ[R] a = e.symm z at ha
  exact (congrArg e ha).trans (e.apply_symm_apply z)

end Sections

/-- A map to an affine scheme factors through an affine scheme as soon as
all its coordinates descend across an injective pullback. -/
private theorem affine_factor {U X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (p : U ⟶ X) (f : U ⟶ Y) (hinj : Function.Injective p.appTop.hom)
    (hr : ∀ b : Γ(Y, ⊤), ∃ a, p.appTop.hom a = f.appTop.hom b) :
    ∃ g : X ⟶ Y, p ≫ g = f := by
  choose t ht using hr
  let q : Γ(Y, ⊤) →+* Γ(X, ⊤) :=
    { toFun := t
      map_one' := hinj (by rw [ht, map_one, map_one])
      map_mul' := fun a b => hinj (by simp only [map_mul, ht])
      map_zero' := hinj (by rw [ht, map_zero, map_zero])
      map_add' := fun a b => hinj (by simp only [map_add, ht]) }
  let g : X ⟶ Y := X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom q) ≫ Y.isoSpec.inv
  have hg : g.appTop = CommRingCat.ofHom q := by
    apply Spec.map_injective
    apply (cancel_epi X.isoSpec.hom).mp
    rw [Scheme.isoSpec_hom_naturality]
    simp [g]
  refine ⟨g, ext_of_isAffine ?_⟩
  rw [Scheme.Hom.comp_appTop, hg]
  ext b
  exact ht b

section Extension
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Over (Spec (CommRingCat.of R))} [Smooth X.hom] [IsAffine Y.left]

/-- Extend a generic morphism of an affine chart by testing every section. -/
private theorem affine_extension [IsAffine X.left]
    (f : ringBaseChange R K X ⟶ ringBaseChange R K Y)
    (hf : ∀ x : RationalPoint R X, ∃ y : RationalPoint R Y,
      genericSection K x ≫ f = genericSection K y) :
    ∃ g : X ⟶ Y, (Over.pullback (Spec.algebraMap R K)).map g = f := by
  let b := Spec.algebraMap R K
  let p := pullback.fst X.hom b
  let q := pullback.fst Y.hom b
  have hinj : Function.Injective p.appTop.hom := by
    have hfl : Flat (Spec.algebraMap R (AffineCoordinateRing R X)) := by
      rw [affineCoordinateSpecMap]
      infer_instance
    have : Module.Flat R (AffineCoordinateRing R X) :=
      RingHom.flat_algebraMap_iff.mp (HasRingHomProperty.Spec_iff.mp hfl)
    intro a a' h
    apply IntegralPointIsoCriterion.includeRight_injective R K (AffineCoordinateRing R X)
    apply (ringBaseChangeCoordinateAlgEquiv R K X).injective
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
      ringBaseChangeCoordinateAlgEquiv_one_tmul, ringBaseChangeCoordinateAlgEquiv_one_tmul]
    exact h
  have hr : ∀ c : Γ(Y.left, ⊤), ∃ a, p.appTop.hom a = (f.left ≫ q).appTop.hom c := by
    intro c
    rw [Scheme.Hom.comp_appTop]
    change ∃ a, p.appTop.hom a = affineCoordinatePullback K f (q.appTop.hom c)
    apply chart_integral K (X := X)
    intro x
    obtain ⟨y, hy⟩ := hf x
    rw [rationalPointAlgebraHom_pullback, hy]
    have he := eval_one_tmul K y c
    rw [ringBaseChangeCoordinateAlgEquiv_one_tmul] at he
    exact ⟨_, he.symm⟩
  obtain ⟨g, hg⟩ := affine_factor p (f.left ≫ q) hinj hr
  have hw : g ≫ Y.hom = X.hom := by
    have he : p ≫ g ≫ Y.hom = p ≫ X.hom := by
      rw [← Category.assoc, hg, Category.assoc]
      dsimp only [p, q]
      rw [pullback.condition, pullback.condition, ← Category.assoc]
      exact congrArg (fun t => t ≫ b) (Over.w f)
    apply ext_of_isAffine
    replace he := congrArg Scheme.Hom.appTop he
    rw [Scheme.Hom.comp_appTop p, Scheme.Hom.comp_appTop p] at he
    ext a
    exact hinj (ConcreteCategory.congr_hom he a)
  refine ⟨Over.homMk g hw, Over.OverMorphism.ext ?_⟩
  apply pullback.hom_ext
  · exact (pullback.lift_fst (p ≫ g) (pullback.snd X.hom b)
      (show (p ≫ g) ≫ Y.hom = _ by rw [Category.assoc, hw]; exact pullback.condition)).trans hg
  · exact (Over.w _).trans (Over.w f).symm

end Extension

section Cover
variable {S T : Scheme.{u}} {X : Over S}

private abbrev chart (X : Over S) (U : X.left.OpenCover.{u}) (i : U.I₀) : Over S :=
  Over.mk (U.f i ≫ X.hom)

private abbrev inclusion (X : Over S) (U : X.left.OpenCover.{u}) (i : U.I₀) : chart X U i ⟶ X :=
  Over.homMk (U.f i) rfl

/-- The restrictions to the base-changed charts determine a morphism. -/
private theorem cover_ext (U : X.left.OpenCover.{u}) (b : T ⟶ S) {Y : Over T}
    {f g : (Over.pullback b).obj X ⟶ Y}
    (h : ∀ i, (Over.pullback b).map (inclusion X U i) ≫ f =
      (Over.pullback b).map (inclusion X U i) ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply (U.pullback₁ (pullback.fst X.hom b)).hom_ext
  intro i
  let p := pullback.fst X.hom b
  let a := pullback.fst p (U.f i)
  let c := pullback.snd p (U.f i)
  let v : pullback p (U.f i) ⟶ pullback (U.f i ≫ X.hom) b :=
    pullback.lift c (a ≫ pullback.snd X.hom b) (by
      rw [← Category.assoc, ← pullback.condition, Category.assoc, Category.assoc,
        ← pullback.condition])
  have hv : v ≫ ((Over.pullback b).map (inclusion X U i)).left = a := by
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]
      exact (pullback.lift_fst_assoc c (a ≫ pullback.snd X.hom b) _ (U.f i)).trans
        pullback.condition.symm
    · simp only [Over.pullback_map_left, Category.assoc, pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  change a ≫ f.left = a ≫ g.left
  rw [← hv, Category.assoc, Category.assoc]
  exact congrArg (fun z => v ≫ z.left) (h i)

end Cover

section Extension
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Over (Spec (CommRingCat.of R))} [Smooth X.hom] [IsAffine Y.left]

/-- The affine extensions agree by generic rigidity on the smooth intersections. -/
private theorem scheme_extension
    (f : (Over.pullback (Spec.algebraMap R K)).obj X ⟶
      (Over.pullback (Spec.algebraMap R K)).obj Y)
    (hf : ∀ x : RationalPoint R X, ∃ y : RationalPoint R Y,
      genericSection K x ≫ f = genericSection K y) :
    ∃ g : X ⟶ Y, (Over.pullback (Spec.algebraMap R K)).map g = f := by
  let U := X.left.affineCover
  let F := Over.pullback (Spec.algebraMap R K)
  have h (i : U.I₀) : ∃ g : chart X U i ⟶ Y, F.map g = F.map (inclusion X U i) ≫ f := by
    have : IsAffine (chart X U i).left := inferInstanceAs (IsAffine (Spec _))
    have : Smooth (chart X U i).hom := inferInstanceAs (Smooth (U.f i ≫ X.hom))
    apply affine_extension (X := chart X U i) (Y := Y) (K := K)
    intro x
    obtain ⟨y, hy⟩ := hf (x ≫ inclusion X U i)
    refine ⟨y, ?_⟩
    rw [genericSection_comp, Category.assoc] at hy
    exact hy
  choose g hg using h
  have hc : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ (g i).left =
      pullback.snd (U.f i) (U.f j) ≫ (g j).left := by
    intro i j
    let W := Over.mk (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ X.hom)
    let a : W ⟶ chart X U i := Over.homMk (pullback.fst _ _) rfl
    let c : W ⟶ chart X U j := Over.homMk (pullback.snd _ _) (pullback.condition_assoc X.hom).symm
    have hac : a ≫ inclusion X U i = c ≫ inclusion X U j :=
      Over.OverMorphism.ext pullback.condition
    have : Flat W.hom := inferInstanceAs (Flat (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ X.hom))
    have he : F.map (a ≫ g i) = F.map (c ≫ g j) := by
      rw [F.map_comp, F.map_comp, hg, hg, ← Category.assoc, ← Category.assoc,
        ← F.map_comp, ← F.map_comp, hac]
    exact congrArg (fun z => z.left) (Langlands.AbelianScheme.genericFibre_map_injective K he)
  let m := U.glueMorphisms (fun i => (g i).left) hc
  have hm (i) : U.f i ≫ m = (g i).left := U.ι_glueMorphisms _ hc i
  have hw : m ≫ Y.hom = X.hom := by
    apply U.hom_ext
    intro i
    rw [← Category.assoc, hm]
    exact (g i).w
  let t : X ⟶ Y := Over.homMk m hw
  refine ⟨t, cover_ext U _ (fun i => ?_)⟩
  have ht : inclusion X U i ≫ t = g i := Over.OverMorphism.ext (hm i)
  change F.map _ ≫ F.map t = F.map _ ≫ f
  rw [← F.map_comp, ht, hg]

end Extension

section Bounded
open ValuativeRel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [ValuativeRel K]
    {X : Over (Spec (CommRingCat.of R))} {Z : Over (Spec (CommRingCat.of K))}

omit [IsDomain R] in
private theorem factor_section (U : X.left.OpenCover.{u}) (x : RationalPoint R X) :
    ∃ i, ∃ y : RationalPoint R (chart X U i), y ≫ inclusion X U i = x := by
  obtain ⟨i, z, hz⟩ := U.exists_eq (x.left (IsLocalRing.closedPoint R))
  have hr : Set.range x.left ⊆ Set.range (U.f i) := by
    rintro _ ⟨s, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint s).map x.left.continuous).mem_open
      (IsOpenImmersion.isOpen_range (U.f i)) ⟨z, hz⟩
  let t := IsOpenImmersion.lift (U.f i) x.left hr
  have ht : t ≫ U.f i = x.left := IsOpenImmersion.lift_fac _ _ _
  have hw : t ≫ (chart X U i).hom = 𝟙 _ := by
    change t ≫ U.f i ≫ X.hom = _
    rw [← Category.assoc, ht]
    exact x.w
  exact ⟨i, Over.homMk t hw, Over.OverMorphism.ext ht⟩

private theorem finite_bound {I : Type u} [Fintype I] (c : I → K) (hc : ∀ i, c i ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ∀ i, c i ≤ᵥ b := by
  classical
  suffices ∀ s : Finset I, ∃ b : K, b ≠ 0 ∧ ∀ i ∈ s, c i ≤ᵥ b by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨b, hb, h⟩ := ih
    rcases vle_total (c i) b with hi | hi
    · refine ⟨b, hb, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact h j hj
    · refine ⟨c i, hc i, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · exact (h j hj).trans hi

/-- Quasi-compactness allows the chart denominators to give one bound
for each regular function on the affine generic target. -/
private theorem bounded_sections [QuasiCompact X.hom] [IsAffine Z.left]
    (hR : ∀ r : R, algebraMap R K r ≤ᵥ 1) (f : (Over.pullback (Spec.algebraMap R K)).obj X ⟶ Z)
    (a : AffineCoordinateRing K Z) :
    ∃ b : K, b ≠ 0 ∧ ∀ x : RationalPoint R X,
      rationalPointAlgebraHom K Z (genericSection K x ≫ f) a ≤ᵥ b := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  let U := X.left.affineCover.finiteSubcover
  have hc (i : U.I₀) : ∃ b : K, b ≠ 0 ∧ ∀ y : RationalPoint R (chart X U i),
      rationalPointAlgebraHom K Z (genericSection K (y ≫ inclusion X U i) ≫ f) a ≤ᵥ b := by
    have : IsAffine (chart X U i).left := by
      change IsAffine (U.X i)
      dsimp only [U, Scheme.OpenCover.finiteSubcover_X]
      infer_instance
    let t : ringBaseChange R K (chart X U i) ⟶ Z :=
      (Over.pullback (Spec.algebraMap R K)).map (inclusion X U i) ≫ f
    obtain ⟨s, hs, h⟩ := chart_denominator K (X := chart X U i) (affineCoordinatePullback K t a)
    have hne : algebraMap R K s ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hs
    refine ⟨(algebraMap R K s)⁻¹, inv_ne_zero hne, fun y => ?_⟩
    rw [genericSection_comp, Category.assoc]
    change rationalPointAlgebraHom K Z (genericSection K y ≫ t) a ≤ᵥ _
    rw [← rationalPointAlgebraHom_pullback, ← mul_vle_mul_iff_right (zero_vlt_iff.mpr hne),
      mul_inv_cancel₀ hne]
    obtain ⟨r, hr⟩ := h y
    rw [← hr]
    exact hR r
  choose c hc' hc using hc
  obtain ⟨b, hb, h⟩ := finite_bound c hc'
  refine ⟨b, hb, fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := factor_section U x
  exact (hc i y).trans (h i)

end Bounded

section Groups
open CategoryTheory.MonoidalCategory CategoryTheory.MonObj
open scoped CategoryTheory.Obj
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
  CategoryTheory.Over.braidedCategory

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {T : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K T)

omit [IsDomain R] [IsFractionRing R K] in
private theorem section_eq (H : GroupScheme (Spec (CommRingCat.of R))) (x : rationalPoints H) :
    genericSection K x = baseChangeSectionHom (Spec.algebraMap R K) H x := by
  apply Over.OverMorphism.ext
  exact (baseChangeSectionHom_left _ _ _).symm

/-- The extension of the underlying scheme map preserves the unit and
multiplication since its restriction does. -/
private theorem group_extension [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    (H : GroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom]
    (e : (GroupScheme.baseChange (Spec.algebraMap R K)).obj H ≅ T)
    (he : ∀ x : rationalPoints H, rationalPoints.map e.hom
      (baseChangeSectionHom (Spec.algebraMap R K) H x) ∈ M.integralPoints) :
    ∃! g : H ⟶ M.group,
      (GroupScheme.baseChange (Spec.algebraMap R K)).map g ≫ M.genericIso.hom = e.hom := by
  let b := Spec.algebraMap R K
  let f := e.hom ≫ M.genericIso.inv
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have hf (x : RationalPoint R H.X) : ∃ y : RationalPoint R M.group.X,
      genericSection K x ≫ f.hom.hom = genericSection K y := by
    obtain ⟨y, hy⟩ := he x
    refine ⟨y, ?_⟩
    rw [section_eq H, section_eq M.group]
    have h := congrArg (fun z => z ≫ M.genericIso.inv.hom.hom) hy
    simp only [integralPointMap, MonoidHom.comp_apply, rationalPoints.map_apply,
      Category.assoc, ← Grp.comp_hom_hom, CategoryTheory.Iso.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id] at h
    exact h.symm
  obtain ⟨g, hg⟩ := scheme_extension (X := H.X) (Y := M.group.X) (K := K) f.hom.hom hf
  have : IsMonHom ((Over.pullback b).map g) := by
    rw [show (Over.pullback b).map g = f.hom.hom from hg]
    infer_instance
  have hflat₀ : Flat (𝟙_ (Over (Spec (CommRingCat.of R)))).hom := by
    rw [Over.tensorUnit_hom]
    exact MorphismProperty.id_mem @Flat _
  have hflat₂ : Flat (H.X ⊗ H.X).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  have : IsMonHom g := Langlands.AbelianScheme.isMonHom_of_map (Over.pullback b) g
    (fun _ _ h => Langlands.AbelianScheme.genericFibre_map_injective K h)
    (fun _ _ h => Langlands.AbelianScheme.genericFibre_map_injective K h)
  let g' : H ⟶ M.group := Grp.homMk g
  have hg' : (GroupScheme.baseChange b).map g' ≫ M.genericIso.hom = e.hom := by
    have h : (GroupScheme.baseChange b).map g' = f := by
      apply Grp.hom_ext
      exact hg
    rw [h]
    simp [f]
  refine ⟨g', hg', fun t ht => ?_⟩
  have heq := (cancel_mono M.genericIso.hom).mp (ht.trans hg'.symm)
  apply Grp.hom_ext
  exact Langlands.AbelianScheme.genericFibre_map_injective K (congrArg (fun v => v.hom.hom) heq)

private theorem compatible_iso (hM : M.IsFiniteTypeNeron) (N : IntegralModel R K T)
    (hN : N.IsFiniteTypeNeron) :
    ∃! e : N.group ≅ M.group,
      (GroupScheme.baseChange (Spec.algebraMap R K)).map e.hom ≫ M.genericIso.hom =
        N.genericIso.hom := by
  obtain ⟨f, hf, uf⟩ := hM.2 N.group hN.1 inferInstance N.genericIso
  obtain ⟨g, hg, _⟩ := hN.2 M.group hM.1 inferInstance M.genericIso
  have hfg : f ≫ g = 𝟙 _ := by
    apply hom_eq_of_generic
    apply (cancel_mono N.genericIso.hom).mp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hg, hf]
  have hgf : g ≫ f = 𝟙 _ := by
    apply hom_eq_of_generic
    apply (cancel_mono M.genericIso.hom).mp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hf, hg]
  exact ⟨⟨f, g, hfg, hgf⟩, hf, fun e he => CategoryTheory.Iso.ext (uf e.hom he)⟩

end Groups
end NeronCriterion

open NeronCriterion
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- A smooth model attaining the greatest bounded subgroup has the finite type
Néron property, with injective section map and unique compatible isomorphisms. -/
theorem finiteTypeNeronOfBounded : FiniteTypeNeronOfBoundedStatement.{u} := by
  intro k _ _ T _ M hM hB
  have : IsAlgClosed (IsLocalRing.ResidueField (PowerSeries k)) :=
    IsAlgClosed.of_ringEquiv k _ PowerSeries.residueFieldOfPowerSeries.symm
  have hR (r : PowerSeries k) : algebraMap (PowerSeries k) (LaurentSeries k) r ≤ᵥ 1 := by
    rw [Langlands.LocalField.Laurent.vle_iff, map_one]
    exact (LaurentSeries.val_le_one_iff_eq_coe k _).mpr ⟨r, rfl⟩
  have hN : M.IsFiniteTypeNeron := by
    refine ⟨hM, ?_⟩
    intro H hH hqc e
    let φ := (rationalPoints.map e.hom).comp
      (baseChangeSectionHom (Spec.algebraMap (PowerSeries k) (LaurentSeries k)) H)
    have hφ : IsAlgebraicallyBounded (LaurentSeries k) T.X
        (φ.range : Set (rationalPoints T)) := by
      intro a
      obtain ⟨b, hb, h⟩ := bounded_sections (X := H.X) (Z := T.X) hR e.hom.hom.hom a
      refine ⟨b, hb, ?_⟩
      rintro _ ⟨x, rfl⟩
      specialize h x
      rw [section_eq H] at h
      exact h
    have hle : φ.range ≤ M.integralPoints := hB.2 hφ
    exact group_extension M H e (fun x => hle ⟨x, rfl⟩)
  exact ⟨hN, M.integralPointMap_injective, compatible_iso M hN⟩

end Langlands.GroupScheme.IntegralModel
