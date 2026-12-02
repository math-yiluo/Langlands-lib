import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FinitePushforwardMonodromy
import Langlands.Correspondence.Laumon.FieldPushforwardMonodromy
import Langlands.Correspondence.Laumon.FiniteLowerShriekCohomologySheaf
import Langlands.Correspondence.Laumon.FiniteGenericFibre
import Langlands.Correspondence.Laumon.LocalTermsSwan

/-!
# The generic monodromy of a finite direct image is induced: proof

This module proves `Langlands.Henniart.Laumon.FinitePushforwardGenericMonodromyStatement`
(`finitePushforwardGenericMonodromy`), combining the exactness of a finite direct image on
cohomology sheaves (`curveCohomologySheafFiniteLowerShriekIso`), the generic fibre of a finite
morphism (`genericFibreLowerStarIso`) and the monodromy of a direct image along a finite
separable extension of fields (`nonempty_equiv_fieldMonodromyRepresentation_lisseLowerStar`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **The generic monodromy of a finite direct image is induced.** This is an `ℓ`-adic form of two
steps in Raynaud 1965, §4 (printed p. 134). The proof of Lemme 1 uses the vanishing of the higher
direct images of a finite morphism. The proof of Lemme 2, for a finite Galois extension with group
`G` and a constant `ℓ`-torsion sheaf, describes the generic fibre of the direct image as the
induced module `Hom(G, M')`. -/
theorem finitePushforwardGenericMonodromy : FinitePushforwardGenericMonodromyStatement.{u} := by
  intro k _ _ ℓ _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  intro τ hτ K i U _ hU V _ hV
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let 𝓕 := curveCohomologySheaf ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) i
  let 𝓖 := curveCohomologySheaf ℓ Y.left K i
  let GY : LisseSheaf ℓ (Spec (.of Y.left.functionField)) :=
    ProEtale.LisseSheaf.upperStar ℓ (curveGenericPoint Y.left V) ⟨_, hV⟩
  -- the pullbacks to the generic points, through the nonempty lisse opens
  let eX : (curveGenericPoint X.left U)^*ᵃ[ℓ].obj ((U.ι)^*ᵃ[ℓ].obj 𝓕) ≅
      (X.left.fromSpecStalk (genericPoint X.left))^*ᵃ[ℓ].obj 𝓕 :=
    (adicUpperStarComp ℓ (curveGenericPoint X.left U) U.ι).symm.app 𝓕 ≪≫
      (adicUpperStarCongr ℓ (curveGenericPoint_ι U)).app 𝓕
  let eY : (curveGenericPoint Y.left V)^*ᵃ[ℓ].obj ((V.ι)^*ᵃ[ℓ].obj 𝓖) ≅
      (Y.left.fromSpecStalk (genericPoint Y.left))^*ᵃ[ℓ].obj 𝓖 :=
    (adicUpperStarComp ℓ (curveGenericPoint Y.left V) V.ι).symm.app 𝓖 ≪≫
      (adicUpperStarCongr ℓ (curveGenericPoint_ι V)).app 𝓖
  -- the generic stalk of `𝓗^i(f_! K)` is the direct image of that of `𝓗^i(K)`
  let e : (ProEtale.LisseSheaf.upperStar ℓ (curveGenericPoint X.left U) ⟨_, hU⟩).obj ≅
      (lisseLowerStar ℓ X.left.functionField Y.left.functionField GY).obj :=
    eX ≪≫ (X.left.fromSpecStalk (genericPoint X.left))^*ᵃ[ℓ].mapIso
        (curveCohomologySheafFiniteLowerShriekIso ℓ f K i) ≪≫
      genericFibreLowerStarIso ℓ f.left hgen 𝓖 ≪≫
      (Spec.map (f.left.functionFieldMap hgen))_*ᵃ[ℓ].mapIso eY.symm
  have e₁ : FiniteRepresentation.Equiv (genericMonodromy X.left U ℓ ⟨_, hU⟩)
      (fieldMonodromyRepresentation ℓ X.left.functionField
        (SeparableClosure X.left.functionField)
        (lisseLowerStar ℓ X.left.functionField Y.left.functionField GY)) :=
    FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ _ _).mapIso
      (ObjectProperty.isoMk _ e))
  obtain ⟨e₂⟩ := nonempty_equiv_fieldMonodromyRepresentation_lisseLowerStar ℓ τ hτ GY
  exact ⟨e₁.trans e₂⟩

end Langlands.Henniart.Laumon
