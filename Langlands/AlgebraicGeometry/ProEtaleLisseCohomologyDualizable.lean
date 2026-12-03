import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import WeilConjectures.TraceFormula.FieldDualizable
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree

/-!
# Complexes with lisse cohomology sheaves are dualizable

A bounded complex of `ℚ̲̄_ℓ`-module objects on the pro-étale site of a scheme whose cohomology
objects are locally free is dualizable in the derived category: it is an iterated extension of
its shifted cohomology objects, each of which is dualizable, and the dualizable objects are
closed under shifts and cones. In particular a bounded constructible `ℚ̄_ℓ`-complex whose
cohomology sheaves are lisse is dualizable, and so is the restriction of a bounded constructible
complex to an open on which its cohomology sheaves are lisse.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.ProEtale

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A locally free `ℚ̲̄_ℓ`-module object placed in any degree `n` is dualizable in the derived
category: the single complex in degree `n` is a bounded complex of dualizable objects. -/
theorem isDualizable_singleFunctor_obj_of_isLocallyFree {X : Scheme.{u}} (n : ℤ)
    (M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))
    (hM : IsLocallyFree (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) M) :
    ambientDualizable ℓ X ((DerivedCategory.singleFunctor _ n).obj M) := by
  let := DerivedCategory.braidedCategory'
    (C := Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))
  refine DerivedCategory.isDualizable_Q_obj
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M) n n fun m ↦ ?_
  by_cases hm : m = n
  · subst hm
    exact IsDualizable.of_iso (HomologicalComplex.singleObjXSelf _ _ M).symm hM.isDualizable
  · exact IsZero.isDualizable (HomologicalComplex.isZero_single_obj_X _ _ _ _ hm)

/-- **A bounded complex with locally free cohomology objects is dualizable** in the derived
category of `ℚ̲̄_ℓ`-module objects: by the truncation triangles it is an iterated extension of its
shifted cohomology objects (`DerivedCategory.exists_iteratedExtensions_of_bounded`), which are
dualizable, and the dualizable objects form a triangulated subcategory. -/
theorem isDualizable_of_bounded_of_isLocallyFree {X : Scheme.{u}}
    (N : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)))
    (hN : DerivedCategory.TStructure.t.bounded N)
    (hH : ∀ n : ℤ, IsLocallyFree (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)
      ((DerivedCategory.homologyFunctor _ n).obj N)) :
    ambientDualizable ℓ X N := by
  let P : ObjectProperty (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :=
    IsLocallyFree (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦ IsLocallyFree.of_iso e h⟩
  obtain ⟨d, hd⟩ := DerivedCategory.exists_iteratedExtensions_of_bounded P N hN hH
  refine DerivedCategory.iteratedExtensions_le P (Q := ambientDualizable ℓ X) ?_ d N hd
  rintro K ⟨n, M, hM, ⟨e⟩⟩
  exact IsDualizable.of_iso e.symm (isDualizable_singleFunctor_obj_of_isLocallyFree ℓ n M hM)

/-- **A bounded constructible complex with lisse cohomology sheaves is dualizable** in the
derived category of `ℚ̲̄_ℓ`-module objects: a lisse `ℓ`-adic sheaf is a locally free module
object (`ProEtale.IsAdicLisseSheaf.isLocallyFree`). -/
theorem isDualizable_obj_of_isAdicLisseSheaf {X : Scheme.{u}}
    (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, IsAdicLisseSheaf (Henniart.Laumon.curveCohomologySheaf ℓ X K n)) :
    ambientDualizable ℓ X K.obj :=
  isDualizable_of_bounded_of_isLocallyFree ℓ K.obj K.property.1 fun n ↦
    (hK n).isLocallyFree.of_iso ((adicSheafEquivCondensedMod ℓ X).counitIso.app _)

/-! The remaining results are relative to a field `k` of positive characteristic `p ≠ ℓ`. -/

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]

/-- A bounded constructible complex with lisse cohomology sheaves on a separated `k`-scheme of
finite type, for a field `k` of positive characteristic `p ≠ ℓ`, is dualizable in
`Dᵇc(Z)⟦ℚ̲̄_ℓ⟧`. -/
theorem isDualizable_of_isAdicLisseSheaf {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] [IsSeparated Z.hom] (K : Dᵇc(Z.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hK : ∀ n : ℤ, IsAdicLisseSheaf (Henniart.Laumon.curveCohomologySheaf ℓ Z.left K n)) :
    IsDualizable K :=
  (isDualizable_iff_isDualizable_obj ℓ K).2 (isDualizable_obj_of_isAdicLisseSheaf ℓ K hK)

/-- **Restriction to a lisse open is dualizable**: if the restrictions to an open `U` of all
cohomology sheaves of a bounded constructible complex `K` are lisse, the restriction of `K` to `U`
is dualizable in `Dᵇc(U)⟦ℚ̲̄_ℓ⟧`, for `K` on a separated `k`-scheme of finite type and a field `k` of
positive characteristic `p ≠ ℓ`. The cohomology sheaves commute with the restriction
(`Langlands.Henniart.Laumon.curveCohomologySheafUpperStarIso`). -/
theorem isDualizable_upperStar_overRestrictι_of_isAdicLisseSheaf {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (U : Y.left.Opens)
    (hK : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
      (Henniart.Laumon.curveCohomologySheaf ℓ Y.left K n))) :
    IsDualizable ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
      (overRestrictι Y U)).obj K) :=
  isDualizable_of_isAdicLisseSheaf ℓ _ fun n ↦
    (hK n).of_iso (Henniart.Laumon.curveCohomologySheafUpperStarIso ℓ (overRestrictι Y U) K n)

/-- The ambient form of `isDualizable_upperStar_overRestrictι_of_isAdicLisseSheaf`: the derived
pullback `L(U.ι)^* K` of `K` to an open `U` on which its cohomology sheaves are lisse is
dualizable in the derived category of `ℚ̲̄_ℓ`-module objects on `U`, again for a field `k` of
positive characteristic `p ≠ ℓ`. -/
theorem isDualizable_leftDerivedUpperStar_ι_of_isAdicLisseSheaf {Y : Over (Spec (.of k))}
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (U : Y.left.Opens)
    (hK : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
      (Henniart.Laumon.curveCohomologySheaf ℓ Y.left K n))) :
    ambientDualizable ℓ U (L((U.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj) :=
  IsDualizable.of_iso
    ((boundedConstructibleUpperStarCompatibility (Profinite.padicAlgClRingObj ℓ) ℓ
      (overRestrictι Y U)).app K)
    (isDualizable_obj_of_isAdicLisseSheaf ℓ _ fun n ↦
      (hK n).of_iso (Henniart.Laumon.curveCohomologySheafUpperStarIso ℓ (overRestrictι Y U) K n))

end Langlands.ProEtale
