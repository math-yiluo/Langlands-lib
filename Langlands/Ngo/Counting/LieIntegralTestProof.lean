import Langlands.Ngo.Counting.LieIntegralTest

/-! # Equivariance and descent of the integral Lie test -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Counting
open Endoscopy.StableOrbit
universe u

section Model

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] {G : GroupScheme (Spec (.of F))} (M : IntegralModel R F G)
  (V : RelativeVector M.group) (W : RelativeVector G)
  (L : Type u) [Field L] [Algebra F L] [Algebra R L] [IsScalarTower R F L]

private theorem lieValue_act (g : G.affinePoints (CommAlgCat.of F L)) (y : cover F L ⟶ W.X) :
    lieModelValue M V W L (W.adjointAction.act g y) =
      V.adjointAction.act (M.genericPointMulEquiv L g) (lieModelValue M V W L y) := by
  let b := Spec.algebraMap R F
  let a := M.lieGenericIso V W
  let g' := g ≫ M.genericIso.inv.hom.hom
  let y' := y ≫ a.inv
  have he : W.adjointAction.act g y ≫ a.inv = (pullAction b V.adjointAction).act g' y' := by
    apply (cancel_mono a.hom).mp
    have hi : M.genericIso.inv.hom.hom ≫ M.genericIso.hom.hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) M.genericIso.inv_hom_id
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id, M.lieGenericIso_act]
    dsimp only [g', y', a]
    erw [Category.assoc, hi, Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (ringPointBaseChangeEquiv R F L V.X).symm he).trans ?_
  change ((ringTestRestrictScalarsIso R F L).inv ≫
    ((Over.mapPullbackAdj b).homEquiv (ringTest F L) V.X).symm
      ((pullAction b V.adjointAction).act g' y')) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  refine (congrArg (fun t => (ringTestRestrictScalarsIso R F L).inv ≫ t)
    (pullAction_apply b V.adjointAction (Z := ringTest F L) g' y')).trans ?_
  rw [V.adjointAction.naturality]
  change _ = V.adjointAction.act
    (((ringTestRestrictScalarsIso R F L).inv ≫ baseChangePointsEquiv b M.group (ringTest F L) g') ≫ 𝟙 _)
    (((ringTestRestrictScalarsIso R F L).inv ≫
      ((Over.mapPullbackAdj b).homEquiv (ringTest F L) V.X).symm y') ≫ 𝟙 _)
  rw [Category.comp_id, Category.comp_id]

private def groundValue (z : RationalPoint F W.X) : RingPoint R V.X F :=
  (ringPointBaseChangeEquiv R F F V.X).symm (rationalPointEquiv F W.X z ≫ (M.lieGenericIso V W).inv)

private theorem groundValue_injective : Function.Injective (groundValue M V W) := by
  intro x y h
  exact (rationalPointEquiv F W.X).injective ((cancel_mono (M.lieGenericIso V W).inv).mp
    ((ringPointBaseChangeEquiv R F F V.X).symm.injective h))

private theorem groundValue_liePointMap (x : RationalPoint R V.X) :
    groundValue M V W (M.liePointMap V W x) =
      (rationalPointEquiv R V.X x).changeRing (Algebra.ofId R F) := by
  let b := Spec.algebraMap R F
  let i : (Over.map b).obj (Over.mk (𝟙 (Spec (.of F)))) ⟶ Over.mk (𝟙 (Spec (.of R))) :=
    Over.homMk b (by simp)
  let E := (Over.mapPullbackAdj b).homEquiv (Over.mk (𝟙 (Spec (.of F)))) V.X
  let a := M.lieGenericIso V W
  have h : rationalPointEquiv F W.X (E (i ≫ x) ≫ a.hom) ≫ a.inv =
      rationalPointEquiv F _ (E (i ≫ x)) := by
    exact (rationalPointEquiv_natural F a.inv (E (i ≫ x) ≫ a.hom)).symm.trans
      (congrArg (rationalPointEquiv F _) (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  refine (congrArg (ringPointBaseChangeEquiv R F F V.X).symm h).trans ?_
  apply RingPoint.ext
  refine (ringPointBaseChangeEquiv_symm_left R F F V.X _).trans ?_
  change _ = Spec.algebraMap R F ≫ (rationalPointEquiv R V.X x).left
  rw [rationalPointEquiv_left, rationalPointEquiv_left]
  exact congrArg (fun f => f.left) (E.symm_apply_apply (i ≫ x))

private theorem lieValue_fixed (z : RationalPoint F W.X) :
    lieModelValue M V W L (fixedSection L z).val =
      (groundValue M V W z).changeRing (IsScalarTower.toAlgHom R F L) := by
  apply RingPoint.ext
  refine (ringPointBaseChangeEquiv_symm_left R F L V.X
    ((fixedSection L z).val ≫ (M.lieGenericIso V W).inv)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => Spec.algebraMap F L ≫ t)
    (ringPointBaseChangeEquiv_symm_left R F F V.X
      (rationalPointEquiv F W.X z ≫ (M.lieGenericIso V W).inv)).symm)
  change ((Spec.algebraMap F L ≫ z.left) ≫ (M.lieGenericIso V W).inv.left) ≫ _ =
    _ ≫ ((rationalPointEquiv F W.X z).left ≫ (M.lieGenericIso V W).inv.left) ≫ _
  erw [rationalPointEquiv_left, Category.assoc, Category.assoc, Category.assoc]

end Model

private theorem groundIntegral_iff {R F : Type u} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {G : GroupScheme (Spec (.of F))} (M : IntegralModel R F G)
    (V : RelativeVector M.group) (W : RelativeVector G) (z : RationalPoint F W.X) :
    groundValue M V W z ∈ Set.range (RingPoint.changeRing (Algebra.ofId R F)) ↔
      z ∈ M.integralLiePoints V W := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(rationalPointEquiv R V.X).symm x, groundValue_injective M V W ?_⟩
    rw [groundValue_liePointMap, Equiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨rationalPointEquiv R V.X x, (groundValue_liePointMap M V W x).symm⟩

/-- Test the image of an injective coefficient map on all affine coordinates. -/
theorem LieIntegralTest.mem_range_changeRing_iff {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (X : Over (Spec (.of R))) [IsAffine X.left]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (p : RingPoint R X T) :
    p ∈ Set.range (RingPoint.changeRing f) ↔
      ∀ a : AffineCoordinateRing R X, affineSchemePointEquiv R X T p a ∈ f.range := by
  constructor
  · rintro ⟨q, rfl⟩ a
    rw [affineSchemePointEquiv_changeRing]
    exact ⟨affineSchemePointEquiv R X S q a, rfl⟩
  · intro h
    exact ⟨IntegralModel.affinePointLift X f hf p h, IntegralModel.affinePointLift_changeRing _ _ _ _ _⟩

section Valued

variable {F L : Type u} [Field F] [Field L] [ValuativeRel F] [ValuativeRel L]
  [Algebra F L] [ValuativeExtension F L]

local instance : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
  constructor
  intro x y
  change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
    ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

private theorem reflectIntegral (X : Over (Spec (.of ↥𝒪[F]))) [IsAffine X.left]
    (p : RingPoint ↥𝒪[F] X F) :
    p.changeRing (IsScalarTower.toAlgHom ↥𝒪[F] F L) ∈
      Set.range (RingPoint.changeRing (IsScalarTower.toAlgHom ↥𝒪[F] ↥𝒪[L] L)) ↔
      p ∈ Set.range (RingPoint.changeRing (Algebra.ofId ↥𝒪[F] F)) := by
  rw [LieIntegralTest.mem_range_changeRing_iff X _ (IsFractionRing.injective ↥𝒪[L] L),
    LieIntegralTest.mem_range_changeRing_iff X _ (IsFractionRing.injective ↥𝒪[F] F), affineSchemePointEquiv_changeRing]
  exact forall_congr' fun a => IntegralModel.integerRange_intersection (L := L)
    (affineSchemePointEquiv ↥𝒪[F] X F p a)

/-- The test defined by the integral Lie scheme is equivariant in model coordinates,
invariant under integral elements and reflected on rational points. -/
theorem lieIntegralTest_spec : LieIntegralTestStatement.{u} := by
  intro F L _ _ _ _ _ _ G M V W U D
  refine ⟨lieValue_act M V W L, ?_, ?_⟩
  · intro g hg y hy
    have hg' : g ∈ (M.baseChange ↥𝒪[L] L).coefficientIntegralPoints F L := by
      rw [IntegralModel.coefficientIntegralPoints_eq_map]
      exact hg
    have hg'' := (M.mem_baseChange_coefficientIntegralPoints_iff ↥𝒪[L] L g).mp hg'
    let f := IsScalarTower.toAlgHom ↥𝒪[F] ↥𝒪[L] L
    have hy' : lieModelValue M V W L y ∈ Set.range (RingPoint.changeRing f) := hy
    change lieModelValue M V W L (W.adjointAction.act g y) ∈ Set.range (RingPoint.changeRing f)
    refine ⟨V.adjointAction.act hg''.choose hy'.choose, ?_⟩
    rw [lieValue_act, IntegralModel.genericPointMulEquiv_apply]
    exact (V.adjointAction.naturality (ringTestMap _ f) hg''.choose hy'.choose).trans
      (congrArg₂ V.adjointAction.act hg''.choose_spec hy'.choose_spec)
  · intro z
    have := V.affine
    let _ : IsAffine V.X.left := isAffine_of_isAffineHom V.X.hom
    change lieModelValue M V W L (fixedSection L z).val ∈
      Set.range (RingPoint.changeRing (IsScalarTower.toAlgHom ↥𝒪[F] ↥𝒪[L] L)) ↔ _
    rw [lieValue_fixed, reflectIntegral, groundIntegral_iff]

end Valued

end Langlands.Ngo.Counting
