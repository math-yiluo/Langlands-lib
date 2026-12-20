import Langlands.Endoscopy.Weighted.LieIntegralChart
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Integral points of the ambient torus in geometric coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard StableOrbit Ramification.Local LieLatticePoints LieTorusTwist
open ClassFieldTheory.Local Multiplicative Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u i j

namespace LieIntegralChart

private theorem sectionOfUnits_injective (E K : Type u) [Field E] [Field K] [Algebra E K]
    (N : Type u) [Finite N] : Function.Injective (sectionOfUnits E K N) := by
  intro p q h
  have h' := (splitTorus.pointsEquiv N (ringTest E K)).symm.injective h
  funext n
  apply Units.ext
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).injective
  exact congrArg Units.val (congrFun h' n)

private theorem genericSplitTorusHom_mono {R E : Type u} [CommRing R] [IsDomain R] [Field E]
    [Algebra R E] [IsFractionRing R E] {G : GroupScheme (Spec (CommRingCat.of E))}
    (L : IntegralModel R E G) {N : Type u} [Finite N]
    (i : splitTorus (Spec (CommRingCat.of R)) N ⟶ L.group) (hi : IsClosedSubgroup i) :
    Mono (L.genericSplitTorusHom i).hom.hom := by
  unfold IntegralModel.genericSplitTorusHom IntegralModel.genericHom
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom]
  change Mono (((Grp.forget _).mapIso (splitTorus.baseChangeIso (Spec.algebraMap R E) N)).inv ≫
    ((GroupScheme.baseChange (Spec.algebraMap R E)).map i).hom.hom ≫
      ((Grp.forget _).mapIso L.genericIso).hom)
  refine mono_comp' ?_ (mono_comp' (hi.baseChange (Spec.algebraMap R E)).mono_overHom ?_)
  · infer_instance
  · exact (fun {X Y : Over (Spec (CommRingCat.of E))} (e : X ≅ Y) =>
      (inferInstance : Mono e.hom)) ((Grp.forget _).mapIso L.genericIso)

variable {F E K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  (O : LocalField.TopologicalData F E)
  {G : GroupScheme (Spec (CommRingCat.of F))} (H : LocalFieldIntegralModel F G)
  {N : Type u} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group)

private theorem generic_injective (K : Type u) [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] (hi : IsClosedSubgroup i) : Function.Injective (generic O H i K) := by
  have := genericSplitTorusHom_mono (lieModelExtension O H) i hi
  intro p q h
  apply sectionOfUnits_injective E K N
  apply (cancel_mono ((lieModelExtension O H).genericSplitTorusHom i).hom.hom).mp
  exact (affinePointsBaseChangeMulEquiv F E K G).symm.injective h

variable [IsGalois F E] {M : Type*} [AddCommGroup M]
  (ρ : Representation ℤ (E ≃ₐ[F] E) M) (b : Module.Basis N ℤ M)

theorem incl_injective (hi : IsClosedSubgroup i) : Function.Injective (incl O H i ρ b K) := by
  intro p q h
  have h' : (fun n => coords _ _ ρ p (ofAdd (b n))) = fun n => coords _ _ ρ q (ofAdd (b n)) :=
    generic_injective O H i K hi h
  have h'' : (coords _ _ ρ p).toAdditiveRight.toIntLinearMap =
      (coords _ _ ρ q).toAdditiveRight.toIntLinearMap := by
    apply b.ext
    intro n
    exact congrArg Additive.ofMul (congrFun h' n)
  apply (coords _ _ ρ).injective
  apply MonoidHom.ext
  intro x
  exact congrArg Additive.toMul (DFunLike.congr_fun h'' x.toAdd)

/-- Integral points of the group whose geometric points are in the given torus. -/
def integralTorus (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] :
    Subgroup (rationalPoints G) :=
  H.integralPoints ⊓ (incl O H i ρ b K).range.comap
    ((GaloisPoint.extend F K G).comp (rationalCoeffEquiv F G).toMonoidHom)

variable (hi : IsClosedSubgroup i)

private def preimage (g : integralTorus O H i ρ b K) :
    LieLatticePoints (galoisMap F E K) K ρ := g.property.2.choose

private theorem preimage_spec (g : integralTorus O H i ρ b K) :
    incl O H i ρ b K (preimage O H i ρ b g) =
      GaloisPoint.extend F K G (rationalCoeffEquiv F G g.val) := g.property.2.choose_spec

/-- Recover the unique geometric coordinates of an integral torus point. -/
def coordinates (K : Type u) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    (hi : IsClosedSubgroup i) :
    integralTorus O H i ρ b K →* LieLatticePoints (galoisMap F E K) K ρ where
  toFun := preimage O H i ρ b
  map_one' := by
    apply incl_injective O H i ρ b hi
    rw [preimage_spec, Subgroup.coe_one, map_one, map_one, map_one]
  map_mul' g h := by
    apply incl_injective O H i ρ b hi
    rw [map_mul, preimage_spec, preimage_spec, preimage_spec, Subgroup.coe_mul, map_mul, map_mul]

theorem incl_coordinates (g : integralTorus O H i ρ b K) :
    incl O H i ρ b K (coordinates O H i ρ b K hi g) =
      GaloisPoint.extend F K G (rationalCoeffEquiv F G g.val) := preimage_spec O H i ρ b g

theorem coordinates_fixed
    (he : ∀ (τ : K ≃ₐ[F] K) q,
      incl O H i ρ b K (τ • q) = GaloisPoint.conjugate F K G τ (incl O H i ρ b K q))
    (g : integralTorus O H i ρ b K) (τ : K ≃ₐ[F] K) :
    τ • coordinates O H i ρ b K hi g = coordinates O H i ρ b K hi g := by
  apply incl_injective O H i ρ b hi
  rw [he, incl_coordinates, GaloisPoint.conjugate_extend]

end LieIntegralChart
end Langlands.Endoscopy.Weighted
