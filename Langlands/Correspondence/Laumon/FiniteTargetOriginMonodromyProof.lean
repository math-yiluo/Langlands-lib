import Langlands.Correspondence.Laumon.FiniteTargetOriginGenericSections
import Langlands.Tactic.OpaqueElaboration

/-!
# The generic monodromy at the origin of the dual line is the nearby stalk, naturally

Proof of `FiniteTargetOriginMonodromyStatement` (module `LocalFourierFiniteTargetPhaseInputs`):
for a bounded constructible complex `M` on the line, restricted to the henselian trait `S₀` at the
origin, the stalk at the closed point of the nearby cycles on the identity chart is identified with
the generic monodromy of `(𝓗ⁿ M)|η₀` by a `ℚ̄_ℓ`-linear isomorphism carrying the monodromy action
to the arithmetic stalk action, naturally in `M` (SGA 7 XIII (2.1.4); Laumon 1987, (2.3.2)).

The isomorphism is `finiteTargetMonodromyEquiv` of `FiniteTargetOriginGenericSections`, built
from two parametrizations by the morphisms on the geometric generic fibre. This module proves that
the parametrization of the nearby stalk carries the action of `g : M ⟶ M'` on the geometric
generic fibre to the map of nearby stalks induced by `g` (`finiteTargetGenericStalkHom_comp_map`),
deduces the naturality of `finiteTargetMonodromyEquiv` and concludes
(`finiteTargetOriginMonodromy`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section PointSections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F]

/-- The inverse of `pointSectionsHomEquiv` carries composition with `h : P ⟶ P'` to the map
induced by `h` on stalk cohomology. -/
theorem pointSectionsHomEquiv_symm_comp (n : ℤ)
    {P P' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of F))))} (h : P ⟶ P')
    (z : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ P) :
    (pointSectionsHomEquiv Λ n P').symm (z ≫ h) =
      ((DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ h)).hom
        ((pointSectionsHomEquiv Λ n P).symm z) := by
  rw [AddEquiv.symm_apply_eq, pointSectionsHomEquiv_pointComplexMap, AddEquiv.apply_symm_apply]

end PointSections

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid

section Origin

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "x₀" => finiteFourierTargetPoint k
local notation "b₀" => finiteFourierTargetTrait k k (0 : k)
set_option quotPrecheck false in
local notation "B₀[" M "]" => finiteTargetTraitComplex ℓ (0 : k) M
set_option quotPrecheck false in
local notation "G₀[" M ", " n "]" => (lineEndCohomologyFunctor k ℓ .zero n).obj M

/-- Restricting scalars from `Γ(Λ)` to `ℚ̄_ℓ` does not change the underlying function. -/
theorem localFourierStalkScalars_map_hom_apply {A B : ModuleCat.{u + 1} (MonObj.Γ Λℓ)} (X : A ⟶ B) (y : A) :
    ((localFourierStalkScalars ℓ).map X).hom y = X.hom y :=
  rfl

variable {M M' : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}

/-- **Naturality of the nearby stalk.** `finiteTargetGenericStalkHom` carries the action of `g` on
the geometric generic fibre to the map of nearby stalks induced by `g`. -/
theorem finiteTargetGenericStalkHom_comp_map (g : M ⟶ M') (n : ℤ)
    (w : FiniteTargetGenericSections ℓ M n) :
    finiteTargetGenericStalkHom ℓ M' n (finiteTargetGenericMap ℓ g n w) =
      ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
        (finiteTargetNearbyStalkMap ℓ g))).hom (finiteTargetGenericStalkHom ℓ M n w) := by
  have h₁ := genericToNearbyStalkHom_natural Λℓ f₀ x₀ n
    (L((b₀)^*⟦Λℓ⟧).map ((boundedConstructible _).ι.map g)) w
  have h := ((congrArg (pointSectionsHomEquiv Λℓ n (L((x₀)^*⟦Λℓ⟧).obj (chartNearbyCycles Λℓ ι₀ f₀
      (L((b₀)^*⟦Λℓ⟧).obj ((boundedConstructible _).ι.obj M'))))).symm h₁).trans
    (pointSectionsHomEquiv_symm_comp Λℓ n _ _)).trans
    (localFourierStalkScalars_map_hom_apply ℓ _ _).symm
  clear h₁
  delta finiteTargetGenericStalkHom finiteTargetGenericMap
  exact_opaque_unfolding [FiniteTargetGenericSections, finiteTargetTraitComplex,
      finiteTargetNearbyStalkMap, finiteTargetNearbyStalkCohomology, chartNearbyCycles,
      strictChartPullback, pointComplexMap, pointStalkCohomology, pointStalkComplex,
      localFourierStalkScalars, schemeSectionsUnit]
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor,
      DerivedCategory.homologyFunctor, genericToNearbyStalkHom, pointSectionsHomEquiv,
      AlgebraicGeometry.ProEtale.CondensedRing.NearbyCyclesModel.nearbyCycles] h

/-- **Naturality of the identification.** `finiteTargetMonodromyEquiv` carries the stalk map of
`(𝓗ⁿ g)|η₀` on the generic monodromy to the map of nearby stalks induced by `g`. -/
theorem finiteTargetMonodromyEquiv_natural [Fintype k] (g : M ⟶ M') (n : ℤ)
    (x : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) G₀[M, n]) :
    finiteTargetMonodromyEquiv ℓ M' n (lisseStalkMap ℓ (endField k) (endGenericClosure k)
        ((lineEndCohomologyFunctor k ℓ .zero n).map g) x) =
      ((localFourierStalkScalars ℓ).map ((DerivedCategory.homologyFunctor _ n).map
        (finiteTargetNearbyStalkMap ℓ g))).hom (finiteTargetMonodromyEquiv ℓ M n x) :=
  linearEquivOfBijectivePair_natural _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (finiteTargetGenericMap ℓ g n) _ _ (finiteTargetGenericMonodromyHom_comp_map ℓ g n)
    (finiteTargetGenericStalkHom_comp_map ℓ g n) x

end Origin

/-- **The generic monodromy at the origin of the dual line is the nearby stalk, naturally**
(SGA 7 XIII (2.1.4); Laumon 1987, (2.3.2)). -/
theorem finiteTargetOriginMonodromy : FiniteTargetOriginMonodromyStatement.{u} := by
  intro k _ _ ℓ _ _ n
  exact ⟨fun M => finiteTargetMonodromyEquiv ℓ M n,
    fun M => isLocalFourierStalkIdentification_finiteTargetMonodromyEquiv ℓ M n,
    fun M M' g x => finiteTargetMonodromyEquiv_natural ℓ g n x⟩

end Langlands.Henniart.Laumon
