import Langlands.Ngo.LieSectionCoordinates
import Langlands.GroupScheme.Lie.VectorActionProof

/-! # Comparison of Lie sections and tangent vectors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
universe u

section
variable {R : Type u} [CommRing R] {G : GroupScheme (Spec (CommRingCat.of R))}
  [IsAffineHom G.X.hom] (V : RelativeVector G)

private abbrev sectionChart : vectorScheme G ≅ V.X := ((relativeVectorAffine.2 G).2 V).choose

private theorem section_test (x : Additive (lieKernel G R)) :
    (ringTestSelfIso R).hom ≫ lieSectionEquiv V x = vectorPoints G R x ≫ (sectionChart V).hom := by
  have h := (rationalPointEquiv R V.X).apply_symm_apply
    ((Iso.homCongr (Iso.refl _) (sectionChart V)) (vectorPoints G R x))
  change ((ringTestSelfIso R).hom ≫ lieSectionEquiv V x) ≫ 𝟙 _ =
    (𝟙 _ ≫ vectorPoints G R x) ≫ (sectionChart V).hom at h
  rwa [Category.comp_id, Category.id_comp] at h

private theorem section_action (g : rationalPoints G) (x : Additive (lieKernel G R)) :
    V.adjointAction.act g (lieSectionEquiv V x) =
      lieSectionEquiv V (G.adjoint R (AffineWeil.sectionsCoeffEquiv R G g) x) := by
  apply (cancel_epi (ringTestSelfIso R).hom).mp
  rw [V.adjointAction.naturality, section_test, section_test,
    ← ((relativeVectorAffine.2 G).2 V).choose_spec.2.2 _ (vectorActions G).adjoint_spec,
    (vectorActions G).adjoint_spec]
  rfl

private theorem section_value (x : Additive (lieKernel G R)) :
    affineThickeningMap R ≫ (V.points _ (lieSectionEquiv V x)).val.left = x.toMul.val.left := by
  have h := ((relativeVectorAffine.2 G).2 V).choose_spec.1 R x
  rw [← section_test, V.naturality, Over.comp_left] at h
  change affineThickeningMap R ≫ prod.map (𝟙 (Spec (CommRingCat.of R))) (𝟙 dualSpec) ≫
    (V.points _ (lieSectionEquiv V x)).val.left = _ at h
  rwa [prod.map_id_id, Category.id_comp] at h

private theorem section_iso {H : GroupScheme (Spec (CommRingCat.of R))} [IsAffineHom H.X.hom]
    (i : G ≅ H) (W : RelativeVector H) (e : V.X ≅ W.X) (he : IsRelativeVectorIso i V W e)
    (x : Additive (lieKernel G R)) :
    lieSectionEquiv V x ≫ e.hom = lieSectionEquiv W (lieKernelLinearEquiv i R x) := by
  apply (W.points _).injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  have := relativeVectorAffine.1 R
  apply (cancel_epi (affineThickeningMap R)).mp
  rw [he, Over.comp_left, ← Category.assoc, section_value, section_value, lieKernelLinearEquiv_val]
  rfl

variable (K : Type u) [CommRing K] [Algebra R K]
local notation "b" => Spec.algebraMap R K
local notation "T" => Functor.obj (Over.map b) (Over.mk (𝟙 (Spec (CommRingCat.of K))))

private def projBase : T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of R))) := Over.homMk b (by simp)

private theorem section_restriction (x : Additive (lieKernel G R)) :
    affineThickeningMap K ≫ (V.points T (projBase (R := R) K ≫ lieSectionEquiv V x)).val.left =
      (lieKernelMapLinear G (Algebra.ofId R K) x).toMul.val.left := by
  let a : T ⟶ ringTest R K := Over.homMk (𝟙 (Spec (CommRingCat.of K))) (by
    change 𝟙 _ ≫ b = 𝟙 _ ≫ b
    rfl)
  let f := (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (Algebra.ofId R K)).op
  have hp : projBase (R := R) K = a ≫ f ≫ (ringTestSelfIso R).hom := by
    apply Over.OverMorphism.ext
    change b = 𝟙 _ ≫ b ≫ 𝟙 _
    simp
  have h := ((relativeVectorAffine.2 G).2 V).choose_spec.1 K
    (Additive.ofMul (lieKernelMap G (Algebra.ofId R K) x.toMul))
  rw [vectorPoints_naturality, Category.assoc] at h
  rw [hp, Category.assoc, Category.assoc, section_test, V.naturality, Over.comp_left]
  change affineThickeningMap K ≫ prod.map (𝟙 (Spec (CommRingCat.of K))) (𝟙 dualSpec) ≫
    (V.points _ (f ≫ vectorPoints G R x ≫ (sectionChart V).hom)).val.left = _
  rw [prod.map_id_id, Category.id_comp]
  exact h

end

section
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G) (V : RelativeVector M.group) (W : RelativeVector G)

local notation "b" => Spec.algebraMap R K
local notation "S" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

omit [IsAffineHom G.X.hom] in
private theorem section_pull (U : RelativeVector M.genericFibre)
    (j : U.X ≅ (Over.pullback b).obj V.X) (hj : IsRelativeVectorBaseChange b V U j)
    (x : M.LieModule) :
    (Over.mapPullbackAdj b).homEquiv S V.X (projBase (R := R) K ≫ lieSectionEquiv V x) ≫ j.inv =
      lieSectionEquiv U ((kernelBaseChangeLinearEquiv R K M.group K).symm
        (lieKernelMapLinear M.group (Algebra.ofId R K) x)) := by
  let t := (Over.mapPullbackAdj b).homEquiv S V.X (projBase (R := R) K ≫ lieSectionEquiv V x)
  obtain ⟨y, hy⟩ := (lieSectionEquiv U).surjective (t ≫ j.inv)
  change t ≫ j.inv = _
  rw [← hy]
  apply congrArg (lieSectionEquiv U)
  apply (kernelBaseChangeLinearEquiv R K M.group K).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change (affineBaseChangeEquiv R K M.group (DualNumber K) y.toMul.val).left = _
  have h := hj S (lieSectionEquiv U y)
  have hproj : lieSectionEquiv U y ≫ j.hom = t := by
    rw [hy, Category.assoc, j.inv_hom_id, Category.comp_id]
  rw [hproj, show ((Over.mapPullbackAdj b).homEquiv S V.X).symm t = _ from
    Equiv.symm_apply_apply _ _] at h
  rw [affineBaseChangeEquiv_left, ← section_value U y, Category.assoc, ← h]
  exact section_restriction V K x

private theorem section_generic (x : M.LieModule) :
    M.liePointMap V W (lieSectionEquiv V x) =
      lieSectionEquiv W (GenericLie.equiv R G (M.lieMap x)) := by
  let U := (relativeVectorBaseChange.2.1 b V).1.some
  let j := ((relativeVectorBaseChange.2.1 b V).2 U).choose
  let e := (relativeVectorBaseChange.1 M.genericIso U W).choose
  change (Over.mapPullbackAdj b).homEquiv S V.X (projBase (R := R) K ≫ lieSectionEquiv V x) ≫
    j.inv ≫ e.hom = _
  rw [← Category.assoc, section_pull M V U j ((relativeVectorBaseChange.2.1 b V).2 U).choose_spec.1,
    section_iso U M.genericIso W e (relativeVectorBaseChange.1 M.genericIso U W).choose_spec.1,
    M.lieMap_apply]
  unfold IntegralModel.genericLieEquiv
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

end

/-- The section chart intertwines conjugation and carries the Lie lattice onto
the integral sections in the generic Lie scheme. -/
theorem lieSectionCoordinates : LieSectionCoordinatesStatement.{u} := by
  refine ⟨fun _ _ _ _ V g x => section_action V g x, ?_⟩
  intro R K _ _ _ _ _ G _ M V W
  refine ⟨section_generic M V W, fun x => ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨y, rfl⟩ := (lieSectionEquiv V).surjective t
    rw [section_generic] at ht
    exact ⟨y, (GenericLie.equiv R G).eq_symm_apply.mpr ((lieSectionEquiv W).injective ht)⟩
  · rintro ⟨y, hy⟩
    refine ⟨lieSectionEquiv V y, ?_⟩
    rw [section_generic, hy, LinearEquiv.apply_symm_apply]

end Langlands.Ngo
