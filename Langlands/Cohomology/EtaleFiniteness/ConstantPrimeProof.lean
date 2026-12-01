import Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.Proper
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.SepClosedPoint
import WeilConjectures.SixFunctors.Etale.Derived.Finiteness.AbelianConstant
import WeilConjectures.SixFunctors.Etale.Derived.GlobalSections
import WeilConjectures.SixFunctors.Etale.Derived.KunnethInputs.GlobalSections
import WeilConjectures.AlgebraicGeometry.EtaleSheafHExtDerivedComparison
import WeilConjectures.AlgebraicGeometry.EtaleModuleCohomologyForget
import WeilConjectures.AlgebraicGeometry.Sites.ConstantModuleSheafForget

/-!
# Finite étale cohomology of proper schemes with constant `ℤ/ℓ` coefficients, `ℓ` invertible

This file proves `Langlands.Cohomology.ProperConstantPrimeEtaleFinitenessStatement`, the case of
SGA 4 XIV, Corollaire 1.2, for the constant sheaf `ℤ/ℓ` with `ℓ` a prime invertible in an
algebraically closed base field `k`: for `f : X ⟶ Spec k` proper, every group
`Sheaf.H (X.constantZMod ℓ) q` is finite.

The proof works with étale sheaves of modules over the finite ring `Λ = ULift (ZMod ℓ)` and the
derived-category results of the weil-conjectures package. The higher direct images of the
constant sheaf `Λ` along the proper morphism `f` are constructible
(`AlgebraicGeometry.Etale.hasConstructibleDirectImages_of_isProper`). Over the separably closed
point `Spec k`, their derived global sections therefore have finite homology modules
(`AlgebraicGeometry.Etale.moduleFinite_homology_rightDerivedGlobalSections_of_isSepClosed`). The
Leray isomorphism `RΓ(Spec k, Rf_* -) ≅ RΓ(X, -)`
(`AlgebraicGeometry.Etale.rightDerivedLowerStarCompGlobalSectionsIso`) gives a finite `Λ`-module
`Hᵠ(X, Λ)`. Three comparison isomorphisms identify its underlying abelian group with
`Sheaf.H (X.constantZMod ℓ) q`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- SGA 4 XIV, Corollaire 1.2, for the constant sheaf `ℤ/ℓ` with `ℓ` invertible in the base
field: if `X` is proper over `Spec k`, with `k` algebraically closed, and the prime `ℓ` is
nonzero in `k`, then every étale cohomology group `H^q(X, ℤ/ℓ)` is finite. -/
theorem properConstantPrimeEtaleFiniteness {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (ℓ : ℕ) [Fact ℓ.Prime] : ProperConstantPrimeEtaleFinitenessStatement f ℓ := by
  intro hℓ q
  -- The coefficient ring `Λ = ℤ/ℓ`, finite and killed by `ℓ`, which is a unit in `k`.
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  let Λ : Type (u + 1) := ULift.{u + 1} (ZMod ℓ)
  have : Finite Λ := inferInstanceAs (Finite (ULift.{u + 1} (ZMod ℓ)))
  have : HasInvertibleExponent Λ (Spec (.of k)) := by
    refine ⟨ℓ, (Fact.out : ℓ.Prime).pos, ?_, ?_⟩
    · apply (ULift.ringEquiv : ULift.{u + 1} (ZMod ℓ) ≃+* ZMod ℓ).injective
      simp only [map_natCast, map_zero, ZMod.natCast_self]
    · simpa only [map_natCast] using
        (Ne.isUnit hℓ).map (Scheme.ΓSpecIso (.of k)).inv.hom
  -- The constant sheaf `Λ` of `Λ`-modules on `X`, and the complex `K` with `C` in degree `0`.
  let C := (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ)
  have : Scheme.IsConstructibleSheaf C := Etale.isConstructibleSheaf_constantSheaf_self Λ X
  let K := (DerivedCategory.singleFunctor
    (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) 0).obj C
  -- `Hᵠ(Rf_* K)` is a constructible sheaf on `Spec k`, so `Hᵠ(RΓ(Spec k, Rf_* K))` is finite.
  have hc := Etale.hasConstructibleDirectImages_of_isProper (Λ := Λ)
    (𝟙 (Spec (.of k))) f C inferInstance (q : ℤ)
  have hfin := Etale.moduleFinite_homology_rightDerivedGlobalSections_of_isSepClosed
    ((Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor.obj K) (q : ℤ)
    (Scheme.IsConstructibleSheaf.isFiniteSheaf hc)
  -- Leray: `RΓ(Spec k, Rf_* K) ≅ RΓ(X, K)`.
  have hmod : Module.Finite Λ
      ((Etale.cohomology (ModuleCat.{u + 1} Λ) X (q : ℤ)).obj K) :=
    (Module.Finite.equiv_iff
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} Λ) (q : ℤ)).mapIso
        ((Etale.rightDerivedLowerStarCompGlobalSectionsIso
          (ModuleCat.{u + 1} Λ) f).app K)).toLinearEquiv).mp hfin
  have hfinΛ : Finite ((Etale.cohomology (ModuleCat.{u + 1} Λ) X (q : ℤ)).obj K) :=
    Module.finite_of_finite Λ
  -- Pass from sheaves of `Λ`-modules to abelian sheaves: the underlying abelian group of
  -- `Hᵠ(X, C)` is the cohomology of the underlying abelian sheaf of `C`, which is the constant
  -- abelian sheaf `X.constantZMod ℓ`, and that cohomology is `Sheaf.H`.
  obtain ⟨e₄⟩ := Scheme.nonempty_etaleModuleCohomology_forgetIso X Λ q
  let e₅ := (Scheme.constantModuleSheafForgetIso X Λ).app (ModuleCat.of Λ Λ)
  obtain ⟨e₆⟩ := Scheme.nonempty_sheafH_extDerivedIso X q
  let e : (Sheaf.functorH.{u + 1} X.smallEtaleTopology q).obj (X.constantZMod ℓ) ≅
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj
        ((Etale.cohomology (ModuleCat.{u + 1} Λ) X (q : ℤ)).obj K) :=
    e₆.app _ ≪≫
      (DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0 ⋙
        Etale.cohomology AddCommGrpCat.{u + 1} X (q : ℤ)).mapIso e₅.symm ≪≫ (e₄.app C).symm
  exact Finite.of_equiv _ ((forget AddCommGrpCat).mapIso e).toEquiv.symm

end Langlands.Cohomology
