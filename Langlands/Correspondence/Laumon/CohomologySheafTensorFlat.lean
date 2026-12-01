import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.WeilTensorDegreeZero
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import Langlands.Correspondence.Laumon.GeometricTateTwistTrivial
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp
import WeilConjectures.SmoothPurity.TateTwistBoundedConstructible
import WeilConjectures.SixFunctors.ProEtale.Adic.UpperStarKFlat
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor

/-!
# Cohomology sheaves of a tensor product with a flat module

Let `B` be a bounded constructible complex which is a flat module `B₀` over the condensed ring
`ℚ̄_ℓ` placed in degree `0`. Tensoring with `B₀` is exact, so the cohomology sheaves of `K ⊗ B`
are `𝓗ⁱ(K ⊗ B) ≅ E⁻¹(Hⁱ(K) ⊗ B₀)` (`curveCohomologySheafTensorIso`), where `E` is the equivalence
between `ℓ`-adic sheaves and modules over `ℚ̄_ℓ`; equivalently `𝓗ⁱ(K ⊗ B) ≅ 𝓗ⁱ(K) ⊗ E⁻¹(B₀)`
(`nonempty_curveCohomologySheaf_tensor_iso`). If the pullback of `B₀` along a point
`t : Spec Ω ⟶ X` is the unit, then `𝓗ⁱ(K ⊗ B)` and `𝓗ⁱ(K)` have the same stalk dimension at `t`
(`geometricStalkDimension_curveCohomologySheaf_tensor`).

The Tate twists `ℚ̄_ℓ(d)` are locally free, and they pull back to the unit along points with values
in a separably closed field. Hence a Tate twist changes neither the geometric stalk dimensions of
the cohomology sheaves, nor the generic rank, nor the stalk dimensions and stalk ranks at closed
points over a finite field (`genericRank_tensor_tateTwist`, `stalkDimension_tensor_tateTwist`,
`stalkRank_tensor_tateTwist`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Homology

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}}

/-- `Hⁱ(K ⊗ B[0]) ≅ Hⁱ(K) ⊗ B` for a flat module `B`: tensoring with `B` is exact. -/
def homologyTensorSingleIso
    (B : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (hB : ObjectProperty.flat B)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj (K ⊗ (DerivedCategory.singleFunctor _ 0).obj B) ≅
      (DerivedCategory.homologyFunctor _ i).obj K ⊗ B :=
  letI : PreservesFiniteLimits (tensorRight B) := hB.tensorRight.preservesFiniteLimits
  (DerivedCategory.homologyFunctor _ i).mapIso ((derivedTensorRightSingleIso Λ B hB).app K) ≪≫
    ((tensorRight B).mapDerivedCategoryHomologyFunctorIso i).symm.app K

end Homology

section Stalk

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

/-- If the pullback of `B` along `t` is the unit, then `t^* E⁻¹(M ⊗ B) ≅ t^* E⁻¹(M)`, where `E`
is the equivalence between `ℓ`-adic sheaves and modules over the condensed ring `ℚ̄_ℓ`. -/
def upperStarInverseTensorIsoOfUnit {T : Scheme.{u}} (t : T ⟶ X)
    (M B : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))
    (e : (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) t).obj B ≅ 𝟙_ _) :
    (t)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj (M ⊗ B)) ≅
      (t)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj M) :=
  ((upperStarCondensedModInverseIso ℓ t).app (M ⊗ B)).symm ≪≫
    (adicSheafEquivCondensedMod ℓ T).inverse.mapIso
      ((Functor.Monoidal.μIso (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) t)
          M B).symm ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _) ≪≫
    (upperStarCondensedModInverseIso ℓ t).app M

/-- Sheaves whose pullbacks along `t` are isomorphic have the same geometric stalk dimension
at `t`. -/
theorem geometricStalkDimension_eq_of_upperStar_iso {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ X) {H H' : AdicSheaf ℓ X}
    (e : (t)^*ᵃ[ℓ].obj H ≅ (t)^*ᵃ[ℓ].obj H') :
    geometricStalkDimension H t = geometricStalkDimension H' t :=
  ((AdicSheaf.forget _ ⋙ Sheaf.Γ _ _ ⋙ WeilCoefficients.toModuleCat ℓ).mapIso
    e).toLinearEquiv.finrank_eq

/-- A field receiving a ring map from a field in which `n` is nonzero has `n` nonzero. -/
theorem neZero_natCast_of_specHom {k Ω : Type u} [Field k] [Field Ω] (n : ℕ) [NeZero (n : k)]
    (g : Spec (.of Ω) ⟶ Spec (.of k)) : NeZero (n : Ω) := by
  have h := ‹NeZero (n : k)›.of_injective (Spec.fullyFaithful.preimage g).unop.hom.injective
  rwa [map_natCast] at h

/-- The Tate twist `ℚ̄_ℓ,X(d)` of a scheme `X` over a field `k` in which `ℓ` is invertible pulls
back to the unit along a point `t : Spec Ω ⟶ X` with values in a separably closed field. -/
def upperStarTateTwistIsoUnitOfIsSepClosed {k : Type u} [Field k] [NeZero (ℓ : k)]
    (f : X ⟶ Spec (.of k)) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X)
    (d : ℤ) :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) t).obj (tateTwist X ℓ d) ≅ 𝟙_ _ :=
  haveI : NeZero (ℓ : Ω) := neZero_natCast_of_specHom ℓ (t ≫ f)
  upperStarTateTwistIso ℓ t f d ≪≫ (upperStarTateTwistIso ℓ (𝟙 _) (𝟙 (Spec (.of Ω))) d).symm ≪≫
    upperStarTateTwistIsoUnitOfSepClosed ℓ (𝟙 _) (𝟙 (Spec (.of Ω))) d

end Stalk

section CohomologySheaf

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- `𝓗ⁱ(K ⊗ B) ≅ E⁻¹(Hⁱ(K) ⊗ B₀)` when `B` is a flat module `B₀` placed in degree `0`. -/
def curveCohomologySheafTensorIso (K B : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (B₀ : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
    (hB : ObjectProperty.flat B₀) (eB : B.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B₀)
    (i : ℤ) :
    curveCohomologySheaf ℓ X.left (K ⊗ B) i ≅
      (adicSheafEquivCondensedMod ℓ X.left).inverse.obj
        ((DerivedCategory.homologyFunctor _ i).obj K.obj ⊗ B₀) :=
  (adicSheafEquivCondensedMod ℓ X.left).inverse.mapIso
    ((DerivedCategory.homologyFunctor _ i).mapIso (whiskerLeftIso K.obj eB) ≪≫
      homologyTensorSingleIso _ B₀ hB K.obj i)

/-- `𝓗ⁱ(K ⊗ B) ≅ 𝓗ⁱ(K) ⊗ E⁻¹(B₀)` when `B` is a flat module `B₀` placed in degree `0`, for the
tensor product of `ℓ`-adic sheaves. -/
theorem nonempty_curveCohomologySheaf_tensor_iso
    (K B : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (B₀ : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
    (hB : ObjectProperty.flat B₀) (eB : B.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B₀)
    (i : ℤ) :
    Nonempty (curveCohomologySheaf ℓ X.left (K ⊗ B) i ≅
      curveCohomologySheaf ℓ X.left K i ⊗
        (adicSheafEquivCondensedMod ℓ X.left).inverse.obj B₀) := by
  obtain ⟨m⟩ := nonempty_monoidal_adicSheafEquivCondensedMod_functor ℓ X.left
  let : (adicSheafEquivCondensedMod ℓ X.left).functor.Monoidal := m
  let := (adicSheafEquivCondensedMod ℓ X.left).inverseMonoidal
  exact ⟨curveCohomologySheafTensorIso ℓ K B B₀ hB eB i ≪≫
    (Functor.Monoidal.μIso (adicSheafEquivCondensedMod ℓ X.left).inverse _ _).symm⟩

/-- **Tensoring with a flat module trivial at a point preserves the stalk dimensions there.** If
`B` is a flat module `B₀` placed in degree `0` and the pullback of `B₀` along `t : Spec Ω ⟶ X`
is the unit, then `𝓗ⁱ(K ⊗ B)` and `𝓗ⁱ(K)` have the same geometric stalk dimension at `t`. -/
theorem geometricStalkDimension_curveCohomologySheaf_tensor
    (K B : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (B₀ : Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
    (hB : ObjectProperty.flat B₀) (eB : B.obj ≅ (DerivedCategory.singleFunctor _ 0).obj B₀)
    (i : ℤ) {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ X.left)
    (e : (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) t).obj B₀ ≅ 𝟙_ _) :
    geometricStalkDimension (curveCohomologySheaf ℓ X.left (K ⊗ B) i) t =
      geometricStalkDimension (curveCohomologySheaf ℓ X.left K i) t :=
  geometricStalkDimension_eq_of_upperStar_iso ℓ t
    ((t)^*ᵃ[ℓ].mapIso (curveCohomologySheafTensorIso ℓ K B B₀ hB eB i) ≪≫
      upperStarInverseTensorIsoOfUnit ℓ t _ B₀ e)

/-- **Tate twists do not change geometric stalk dimensions.** For a scheme `X` over a field `k`
in which `ℓ` is invertible, `𝓗ⁱ(K ⊗ ℚ̄_ℓ(d))` and `𝓗ⁱ(K)` have the same stalk dimension at every
point with values in a separably closed field. -/
theorem geometricStalkDimension_curveCohomologySheaf_tensor_tateTwist [Fact (ringChar k).Prime]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (d i : ℤ) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X.left) :
    geometricStalkDimension
        (curveCohomologySheaf ℓ X.left (K ⊗ boundedConstructibleTateTwist ℓ X d 0) i) t =
      geometricStalkDimension (curveCohomologySheaf ℓ X.left K i) t := by
  have := neZero_natCast_of_ringChar_ne ℓ (k := k)
  exact geometricStalkDimension_curveCohomologySheaf_tensor ℓ K
    (boundedConstructibleTateTwist ℓ X d 0) (tateTwist X.left ℓ d)
    (isLocallyFree_tateTwist ℓ X.hom d).flat
    ((shiftFunctorZero _ ℤ).app (tateTwistDerived X.left ℓ d)) i t
    (upperStarTateTwistIsoUnitOfIsSepClosed ℓ X.hom t d)

end CohomologySheaf

section TateTwistRank

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- **The generic rank is unchanged by a Tate twist**: `r(K ⊗ ℚ̄_ℓ(d)) = r(K)`. -/
theorem genericRank_tensor_tateTwist [IsIntegral X.left]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (d : ℤ) :
    genericRank ℓ X.left (K ⊗ boundedConstructibleTateTwist ℓ X d 0) = genericRank ℓ X.left K := by
  refine finsum_congr fun i ↦ ?_
  exact congrArg (fun m : ℕ => (i.negOnePow : ℤ) * (m : ℤ))
    ((genericStalk_finrank_eq ℓ X.left _).trans
      ((geometricStalkDimension_curveCohomologySheaf_tensor_tateTwist ℓ X K d i
        (genericGeometricPoint X.left)).trans (genericStalk_finrank_eq ℓ X.left _).symm))

/-- **Stalk dimensions at closed points are unchanged by a Tate twist**:
`dim 𝓗ⁱ(K ⊗ ℚ̄_ℓ(d))_z̄ = dim 𝓗ⁱ(K)_z̄` over a finite field `k`. -/
theorem stalkDimension_tensor_tateTwist [Fintype k]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (d i : ℤ) (z : X.left.finitePoints) :
    stalkDimension k ℓ X (K ⊗ boundedConstructibleTateTwist ℓ X d 0) i z =
      stalkDimension k ℓ X K i z := by
  rw [stalkDimension_eq_geometricStalkDimension k ℓ X _ i z _
      (X.hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z),
    stalkDimension_eq_geometricStalkDimension k ℓ X _ i z _
      (X.hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z),
    geometricStalkDimension_curveCohomologySheaf_tensor_tateTwist]

/-- **Stalk ranks at closed points are unchanged by a Tate twist**:
`r_z(K ⊗ ℚ̄_ℓ(d)) = r_z(K)` over a finite field `k`. -/
theorem stalkRank_tensor_tateTwist [Fintype k]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (d : ℤ) (z : X.left.finitePoints) :
    stalkRank k ℓ X (K ⊗ boundedConstructibleTateTwist ℓ X d 0) z = stalkRank k ℓ X K z :=
  finsum_congr fun i ↦ by rw [stalkDimension_tensor_tateTwist]

end TateTwistRank

end Langlands.Henniart.Laumon
