import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof

/-! # Extension of scheme morphisms between integral models

A morphism of schemes between the generic fibres of two integral models, not necessarily a
homomorphism, extends to the models when it pulls the model coordinates back into the model
coordinates (the first step of the proof of Kaletha–Prasad, Corollary 2.10.10). Over a Henselian
discrete valuation ring with separably closed residue field and a smooth source model, this holds
as soon as the morphism carries integral points to integral points (Kaletha–Prasad,
Corollary 2.10.10, for models of groups). -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open Langlands.AlgebraicGeometry.PointTopology

private theorem exists_affine_over_hom_of_coordinate
    {R : Type u} [CommRing R]
    (X Y : Over (Spec (CommRingCat.of R))) [IsAffine X.left] [IsAffine Y.left]
    (g : AffineCoordinateRing R Y →ₐ[R] AffineCoordinateRing R X) :
    ∃ φ : X ⟶ Y, φ.left.appTop.hom = g.toRingHom := by
  let φ : X.left ⟶ Y.left := X.left.isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Y.left.isoSpec.inv
  have hφ : φ.appTop = CommRingCat.ofHom g.toRingHom := by
    apply Spec.map_injective
    apply (cancel_epi X.left.isoSpec.hom).mp
    rw [Scheme.isoSpec_hom_naturality]
    simp [φ]
  have hw : φ ≫ Y.hom = X.hom := by
    apply (cancel_epi X.left.isoSpec.inv).mp
    rw [← affineCoordinateSpecMap R X]
    dsimp only [φ]
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    rw [Category.assoc, ← affineCoordinateSpecMap R Y, ← Spec.map_comp]
    congr 1
    ext r
    exact g.commutes r
  exact ⟨Over.homMk φ hw, congrArg (fun k => k.hom) hφ⟩

private theorem affine_scheme_hom_ext {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {f g : X ⟶ Y} (h : f.appTop.hom = g.appTop.hom) : f = g := by
  apply (cancel_mono Y.isoSpec.hom).mp
  rw [← Scheme.isoSpec_hom_naturality, ← Scheme.isoSpec_hom_naturality]
  congr 2
  exact CommRingCat.hom_ext h

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  (M : IntegralModel R K G) (N : IntegralModel R K H)

private instance schemeExtensionModelAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

/-- The generic group as a scheme over the integral base. -/
private def genericOverBase : Over (Spec (CommRingCat.of R)) :=
  Over.mk (G.X.hom ≫ Spec.algebraMap R K)

private instance genericOverBaseAffine [IsAffine G.X.left] :
    IsAffine (genericOverBase (R := R) (K := K) (G := G)).left :=
  inferInstanceAs (IsAffine G.X.left)

/-- The restriction morphism from the generic group to its model. -/
private def genericToModel : genericOverBase (R := R) (K := K) (G := G) ⟶ M.group.X :=
  Over.homMk (M.genericIso.inv.hom.hom.left ≫
    pullback.fst M.group.X.hom (Spec.algebraMap R K)) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (fun a => a ≫ Spec.algebraMap R K) (Over.w M.genericIso.inv.hom.hom))

include M in
private theorem genericGroupAffine : IsAffine G.X.left := by
  let : IsAffine M.genericFibre.X.left := by
    change IsAffine (pullback M.group.X.hom (Spec.algebraMap R K))
    infer_instance
  set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
  exact IsAffine.of_isIso M.genericIso.inv.hom.hom.left

/-- **Extension of scheme morphisms from generic coordinates.** A morphism `f : G ⟶ H` of the
underlying schemes of the generic groups extends to a morphism of the underlying schemes of
the models if it pulls every model coordinate of `N` back into the model coordinates of `M`. -/
theorem exists_schemeHom_of_genericCoordinates (f : G.X ⟶ H.X)
    (h : ∀ b : AffineCoordinateRing R N.group.X,
      f.left.appTop.hom (N.genericCoordinate b) ∈ Set.range M.genericCoordinate) :
    ∃ φ : M.group.X ⟶ N.group.X, (Over.pullback (Spec.algebraMap R K)).map φ =
      M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom := by
  let : IsAffine G.X.left := genericGroupAffine M
  let : IsAffine H.X.left := genericGroupAffine N
  let fR : genericOverBase (R := R) (K := K) (G := G) ⟶
      genericOverBase (R := R) (K := K) (G := H) :=
    Over.homMk f.left (by
      change f.left ≫ H.X.hom ≫ Spec.algebraMap R K = G.X.hom ≫ Spec.algebraMap R K
      rw [← Category.assoc, Over.w])
  let pM := affineCoordinatePullback R M.genericToModel
  let pN := affineCoordinatePullback R N.genericToModel
  let q := (affineCoordinatePullback R fR).comp pN
  have hrange : ∀ b : AffineCoordinateRing R N.group.X, ∃ a, pM a = q b := by
    intro b
    exact h b
  choose g hg using hrange
  have hinj : Function.Injective pM := M.genericCoordinate_injective
  let g' : AffineCoordinateRing R N.group.X →ₐ[R] AffineCoordinateRing R M.group.X :=
    { toFun := g
      map_one' := hinj (by rw [hg, map_one, map_one])
      map_mul' := fun a b => hinj (by simp only [map_mul, hg])
      map_zero' := hinj (by rw [hg, map_zero, map_zero])
      map_add' := fun a b => hinj (by simp only [map_add, hg])
      commutes' := fun r => hinj (by rw [hg, q.commutes, pM.commutes]) }
  obtain ⟨φ, hφ⟩ := exists_affine_over_hom_of_coordinate M.group.X N.group.X g'
  have hr : M.genericToModel ≫ φ = fR ≫ N.genericToModel := by
    apply Over.OverMorphism.ext
    apply affine_scheme_hom_ext
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
    ext b
    change pM (φ.left.appTop.hom b) = q b
    rw [hφ]
    exact hg b
  refine ⟨φ, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.pullback_map_left, pullback.lift_fst]
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    apply (cancel_epi M.genericIso.inv.hom.hom.left).mp
    have hh := congrArg (fun a => a.left) hr
    change (M.genericIso.inv.hom.hom.left ≫
      pullback.fst M.group.X.hom (Spec.algebraMap R K)) ≫ φ.left =
      f.left ≫ N.genericIso.inv.hom.hom.left ≫
        pullback.fst N.group.X.hom (Spec.algebraMap R K) at hh
    let eM := (Over.forget _).mapIso ((Grp.forget _).mapIso M.genericIso)
    change eM.inv ≫ pullback.fst M.group.X.hom (Spec.algebraMap R K) ≫ φ.left =
      eM.inv ≫ (eM.hom ≫ f.left ≫ N.genericIso.inv.hom.hom.left) ≫
        pullback.fst N.group.X.hom (Spec.algebraMap R K)
    rw [Category.assoc, eM.inv_hom_id_assoc]
    exact hh
  · exact (Over.w ((Over.pullback (Spec.algebraMap R K)).map φ)).trans
      (Over.w (M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom)).symm

/-- **Extension of scheme morphisms from integral points.** Let `R` be a Henselian discrete
valuation ring with separably closed residue field and fraction field `K`, `M` a smooth
integral model of `G` and `N` an integral model of `H`. A morphism `f : G ⟶ H` of the
underlying schemes that carries every integral point of `M` to an integral point of `N`
extends to a morphism of the underlying schemes of the models. -/
theorem exists_schemeHom_of_integralPoints {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    {G H : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G) (N : IntegralModel R K H) (hM : M.IsSmooth) (f : G.X ⟶ H.X)
    (hf : ∀ g ∈ M.integralPoints, (g ≫ f : rationalPoints H) ∈ N.integralPoints) :
    ∃ φ : M.group.X ⟶ N.group.X, (Over.pullback (Spec.algebraMap R K)).map φ =
      M.genericIso.hom.hom.hom ≫ f ≫ N.genericIso.inv.hom.hom := by
  have : IsAffine G.X.left := genericGroupAffine M
  apply exists_schemeHom_of_genericCoordinates M N f
  intro c
  apply genericCoordinate_mem_range_of_integral_values M hM
  intro g hg
  have h := (N.mem_integralPoints_iff_genericCoordinates (g ≫ f)).mp (hf g hg) c
  have he : GaloisPointComparison.rationalCoeffEquiv K H (g ≫ f) =
      GaloisPointComparison.rationalCoeffEquiv K G g ≫ f := by
    apply Over.OverMorphism.ext
    simp only [GaloisPointComparison.rationalCoeffEquiv_left, Over.comp_left]
  rw [he, GroupScheme.affinePointEvaluation_postcomp] at h
  exact h

end Langlands.GroupScheme.IntegralModel
