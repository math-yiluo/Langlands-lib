import Langlands.Correspondence.Laumon.FiniteVanishingStalkReductionProof
import Langlands.Correspondence.Laumon.NearbyCyclesRationalizationProof

/-!
# Coefficient change and the Galois laws for a system of vanishing cycles

For an arithmetic input, the coefficient comparison of a system is its comparison on
the strict chart followed by the map induced by compatibility of chart pullback with
scalar extension. It is an isomorphism whenever the nearby comparison is. The
system's unit and composition laws on vanishing cycles give the Galois laws on the
stalk at the lift of a rational point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

namespace VanishingCyclesMaps

variable (S : VanishingCyclesMaps ι f)

/-- The maps on the chosen cones give a functor once they satisfy `IsFunctorial`. -/
def chartFunctor (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (hS : S.IsFunctorial) :
    DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι f))) ⥤
    DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))) where
  obj := chartVanishingCycles Λ f
  map := S.map Λ
  map_id := hS.2.1 Λ
  map_comp := hS.2.2 Λ

section Coefficients

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

/-- The coefficient comparison on vanishing cycles of an arithmetic input. -/
def arithmeticCoefficientMap
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).obj
        (vanishingCycles Λ f B) ⟶
      vanishingCycles Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B) :=
  S.coeff a (strictChartPullback Λ ι f B) ≫
    S.map Λ' ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B)

set_option maxHeartbeats 400000 in
/-- The arithmetic coefficient comparison for a compatible system is invertible when the
nearby-cycle comparison is invertible. -/
theorem isIso_arithmeticCoefficientMap (hFun : S.IsFunctorial) (hCoeff : S.IsCoefficientCompatible)
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (h : IsIso (nearbyCyclesCoefficientMap (ι := ι) a f B)) :
    IsIso (S.arithmeticCoefficientMap a B) := by
  let β := (derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).app B
  let Ψ := (traitNearbyModel ι f).nearbyCycles Λ'
  have : IsIso (Ψ.map β.hom) := (Ψ.mapIso β).isIso_hom
  have : IsIso (chartNearbyCyclesCoefficientMap f a (strictChartPullback Λ ι f B) ≫ Ψ.map β.hom) :=
    h
  have hΨ : IsIso (chartNearbyCyclesCoefficientMap f a (strictChartPullback Λ ι f B)) :=
    IsIso.of_isIso_comp_right _ (Ψ.map β.hom)
  exact IsIso.comp_isIso' (hCoeff.2.1 a _ hΨ) ((S.chartFunctor Λ' hFun).mapIso β).isIso_hom

end Coefficients
end VanishingCyclesMaps

set_option maxHeartbeats 400000 in
/-- The vanishing stalk at a lifted rational point has the arithmetic Galois action laws of
the system. -/
theorem rationalVanishingStalkGalois {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (S : VanishingCyclesMaps (endStrictRingHom k) f) (hAct : S.IsEquivariant)
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) :
    rationalPointStalkAction Λ (vanishingCycles Λ f B) (S.act Λ B) x₀ hx₀ 1 = 𝟙 _ ∧
      ∀ σ σ' : Gal(endGenericClosure k/endField k),
        rationalPointStalkAction Λ (vanishingCycles Λ f B) (S.act Λ B) x₀ hx₀ (σ * σ') =
          rationalPointStalkAction Λ (vanishingCycles Λ f B) (S.act Λ B) x₀ hx₀ σ' ≫
            rationalPointStalkAction Λ (vanishingCycles Λ f B) (S.act Λ B) x₀ hx₀ σ := by
  have h := hAct.1 Λ B
  refine ⟨?_, ?_⟩
  · exact_mod_proofs rationalPointStalkAction_one Λ
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) (S.act Λ B) x₀ hx₀ h.unit_law
  · exact_mod_proofs rationalPointStalkAction_mul Λ
      (vanishingCycles Λ (ι := endStrictRingHom k) f B) (S.act Λ B) x₀ hx₀ h.mul_law

end Langlands.Henniart.Laumon
