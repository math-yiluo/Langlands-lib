import Langlands.Geometry.Building.KPMoyPrasadCongruenceEquivariance
import Langlands.Geometry.Building.TameDescent.ComparisonDescent
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension

/-! # Reduction of equivariance to a ramified congruence comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F L : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra (inertiaFixedField F) (inertiaFixedField L)]

variable {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

private instance extendedAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "ιP" => rationalExtend (inertiaFixedField F) (inertiaFixedField L) H
local notation "ιV" => GenericLie.baseChangeMap (fixedFieldIntegers F) (fixedFieldIntegers L)
  (inertiaFixedField L) H

variable {B B' : BuildingData F H}
variable {C C' : BuildingData L (baseChanged (inertiaFixedField F) (inertiaFixedField L) H)}
variable {hB : IsTorus B.centralizer.Z} {hB' : IsTorus B'.centralizer.Z}
variable {hC : IsTorus C.centralizer.Z} {hC' : IsTorus C'.centralizer.Z}
variable {x : B.Apartment} {x' : B'.Apartment} {y : C.Apartment} {y' : C'.Apartment}

/-- Scalar extension of a comparison requires the exact two depth
subgroup and Lie lattice preimages and the square on representatives. -/
structure IsRamifiedComparisonLift {r s n m : ℝ≥0}
    (φ : B.UnramifiedMoyPrasadHom hB x r s) (ψ : C.UnramifiedMoyPrasadHom hC y n m) : Prop where
  points_source :
    (C.minimalCongruentMoyPrasad hC y n).comap ιP = B.minimalCongruentMoyPrasad hB x r
  points_denominator :
    (C.minimalCongruentMoyPrasad hC y m).comap ιP = B.minimalCongruentMoyPrasad hB x s
  lie_source :
    (C.moyPrasadDepthLie hC y n).toAddSubgroup.comap ιV =
      (B.moyPrasadDepthLie hB x r).toAddSubgroup
  lie_denominator :
    (C.moyPrasadDepthLie hC y m).toAddSubgroup.comap ιV =
      (B.moyPrasadDepthLie hB x s).toAddSubgroup
  commutes : MoyPrasadHom.Commutes ιP ιV φ ψ

private theorem baseChangeMap_map (f : H ⟶ H)
    (X : GenericLie (fixedFieldIntegers F) H) :
    ιV (GenericLie.map (fixedFieldIntegers F) f X) =
      GenericLie.map (fixedFieldIntegers L)
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L))).map f)
        (ιV X) := by
  change Additive.ofMul
      (@Lie.kernelFieldExtension (inertiaFixedField F) (inertiaFixedField L) _ _ _ H
        (Lie.targetMap f (inertiaFixedField F) (Additive.toMul X))) =
    Additive.ofMul
      (Lie.targetMap
        ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L))).map f)
        (inertiaFixedField L)
        (@Lie.kernelFieldExtension (inertiaFixedField F) (inertiaFixedField L) _ _ _ H
          (Additive.toMul X)))
  exact congrArg Additive.ofMul (Lie.kernelFieldExtension_target f (Additive.toMul X))

private theorem genericLie_map_iso_bijective {R E : Type u} [CommRing R] [Field E] [Algebra R E]
    {G : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom G.X.hom]
    (θ : G ≅ G) : Function.Bijective (GenericLie.map R θ.hom) := by
  have hcomp (p q : G ⟶ G) (hpq : p ≫ q = 𝟙 G) (X : GenericLie R G) :
      GenericLie.map R q (GenericLie.map R p X) = X := by
    rw [← GenericLie.map_comp, hpq, GenericLie.map_id]
  exact ⟨Function.LeftInverse.injective (g := GenericLie.map R θ.inv)
      (hcomp θ.hom θ.inv θ.hom_inv_id),
    Function.RightInverse.surjective (g := GenericLie.map R θ.inv)
      (hcomp θ.inv θ.hom θ.inv_hom_id)⟩

/-- A congruence comparison in a common ramified extension gives all the
downstairs point, Lie-lattice and quotient transports. -/
theorem equivariance_of_ramifiedComparisonLifts
    (hcong : UnramifiedMoyPrasadCongruenceEquivarianceStatement.{u})
    {θ : H ≅ H} (hθ : C.AutomorphismMapsPoint C'
      ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L))).mapIso θ)
      y y')
    {r s n m : ℝ≥0} (hnm : n ≤ m) (hrange : MoyPrasadCongruenceRange n m)
    {φ : B.UnramifiedMoyPrasadHom hB x r s} {φ' : B'.UnramifiedMoyPrasadHom hB' x' r s}
    {ψ : C.UnramifiedMoyPrasadHom hC y n m} {ψ' : C'.UnramifiedMoyPrasadHom hC' y' n m}
    (hψ : C.IsMoyPrasadCongruenceHom hC y ψ) (hψ' : C'.IsMoyPrasadCongruenceHom hC' y' ψ')
    (hl : IsRamifiedComparisonLift φ ψ) (hl' : IsRamifiedComparisonLift φ' ψ') :
    let f := rationalPoints.map θ.hom
    let d := GenericLie.map (fixedFieldIntegers F) θ.hom
    (∀ t : ℝ≥0, t = r ∨ t = s →
      (B.minimalCongruentMoyPrasad hB x t).map f = B'.minimalCongruentMoyPrasad hB' x' t ∧
      (B.moyPrasadDepthLie hB x t).map d = B'.moyPrasadDepthLie hB' x' t) ∧
    MoyPrasadHom.Commutes f d.toAddMonoidHom φ φ' := by
  let θ₁ := (GroupScheme.baseChange
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L))).mapIso θ
  obtain ⟨ht, hsq⟩ := hcong L _ C C' hC hC' θ₁ y y' hθ n m hnm hrange ψ ψ' hψ hψ'
  have hf (g : rationalPoints H) :
      ιP (rationalPoints.map θ.hom g) = rationalPoints.map θ₁.hom (ιP g) :=
    rationalExtend_map (inertiaFixedField F) (inertiaFixedField L) θ.hom g
  have hd := baseChangeMap_map (L := L) θ.hom
  have hsurj : Function.Surjective (rationalPoints.map θ.hom) := fun g =>
    ⟨(rationalPoints.mapEquiv θ).symm g, (rationalPoints.mapEquiv θ).apply_symm_apply g⟩
  have hinj : Function.Injective (rationalPoints.map θ₁.hom) := fun a b hab =>
    (rationalPoints.mapEquiv θ₁).injective hab
  have hp (t w : ℝ≥0) (hw : w = n ∨ w = m)
      (h₁ : (C.minimalCongruentMoyPrasad hC y w).comap ιP = B.minimalCongruentMoyPrasad hB x t)
      (h₂ : (C'.minimalCongruentMoyPrasad hC' y' w).comap ιP = B'.minimalCongruentMoyPrasad hB' x' t) :
      (B.minimalCongruentMoyPrasad hB x t).map (rationalPoints.map θ.hom) =
        B'.minimalCongruentMoyPrasad hB' x' t :=
    Subgroup.map_eq_of_lifted_square (f := rationalPoints.map θ.hom)
      (f₁ := rationalPoints.map θ₁.hom) hf hsurj hinj h₁ h₂ (ht w hw).1
  have hLsurj := (genericLie_map_iso_bijective (R := fixedFieldIntegers F) θ).surjective
  have hLinj := (genericLie_map_iso_bijective (R := fixedFieldIntegers L) θ₁).injective
  have hlattice (t w : ℝ≥0) (hw : w = n ∨ w = m)
      (h₁ : (C.moyPrasadDepthLie hC y w).toAddSubgroup.comap ιV =
        (B.moyPrasadDepthLie hB x t).toAddSubgroup)
      (h₂ : (C'.moyPrasadDepthLie hC' y' w).toAddSubgroup.comap ιV =
        (B'.moyPrasadDepthLie hB' x' t).toAddSubgroup) :
      (B.moyPrasadDepthLie hB x t).map (GenericLie.map (fixedFieldIntegers F) θ.hom) =
        B'.moyPrasadDepthLie hB' x' t := by
    have hmap : (C.moyPrasadDepthLie hC y w).toAddSubgroup.map
        ((GenericLie.map (fixedFieldIntegers L) θ₁.hom : _ →+ _)) =
        (C'.moyPrasadDepthLie hC' y' w).toAddSubgroup := by
      rw [← Submodule.map_toAddSubgroup]
      exact congrArg Submodule.toAddSubgroup (ht w hw).2
    have h := AddSubgroup.map_eq_of_lifted_square
      (f := (GenericLie.map (fixedFieldIntegers F) θ.hom : _ →+ _))
      (f₁ := (GenericLie.map (fixedFieldIntegers L) θ₁.hom : _ →+ _))
      hd hLsurj hLinj h₁ h₂ hmap
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.map_toAddSubgroup]
    exact h
  refine ⟨?_, ?_⟩
  · intro t h
    rcases h with h | h
    · rw [h]
      exact ⟨hp r n (Or.inl rfl) hl.points_source hl'.points_source,
          hlattice r n (Or.inl rfl) hl.lie_source hl'.lie_source⟩
    · rw [h]
      exact ⟨hp s m (Or.inr rfl) hl.points_denominator hl'.points_denominator,
          hlattice s m (Or.inr rfl) hl.lie_denominator hl'.lie_denominator⟩
  · exact MoyPrasadHom.Commutes.of_lifted_square (ιL := ιV)
      (f := rationalPoints.map θ.hom) (f₁ := rationalPoints.map θ₁.hom)
      (d := (GenericLie.map (fixedFieldIntegers F) θ.hom).toAddMonoidHom)
      (d₁ := (GenericLie.map (fixedFieldIntegers L) θ₁.hom).toAddMonoidHom) hf hd hl.points_source.ge
      hl'.points_source.ge hl.lie_source.ge hl'.lie_source.ge hl'.lie_denominator.le
      hl.commutes hl'.commutes hsq

end Langlands.Geometry.Building.MaximalUnramified
