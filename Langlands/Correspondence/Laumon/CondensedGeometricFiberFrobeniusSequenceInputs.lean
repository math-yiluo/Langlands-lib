import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequence
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Defs

/-! # Inputs of the Frobenius sequence of constructible sheaves

For a finite field `k`, a prime `ℓ ≠ char k`, `Λ = Profinite.padicAlgClRingObj ℓ` and a morphism
`f : X₀ ⟶ Spec k` with geometric fibre `p : X̄ ⟶ X₀`, the property
`Langlands.Henniart.Laumon.condensedFrobeniusSequence ℓ f` of a module object `M` over `Λ_{X₀}`
is the property `Langlands.IsoAlgebra.frobeniusSequence` of `M` for `L = p^*`, `R = p_*` and the
Frobenius structure `e = geometricFiberProjLowerStarFrobeniusIso Λ f`: the sequence
`0 ⟶ M ⟶ p_* p^* M ⟶ p_* p^* M ⟶ 0` with second map `ψ_M - 1` is exact and `p^* M` is
`p_*`-acyclic. For `f = X.hom` it is the conclusion of
`Langlands.Henniart.Laumon.CondensedGeometricFiberFrobeniusSequenceStatement`.

This file states three inputs:

* `CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement`: the property holds for
  pro-étale locally finitely presented module objects;
* `CondensedFrobeniusSequenceOpenExtensionStatement`: it passes from a constructible module object
  on an open subscheme `U` to its extension by zero `(U.ι)_! N`;
* `CondensedFrobeniusSequenceClosedPushforwardStatement`: it passes from a constructible module
  object on a closed subscheme to its pushforward.

The file states them and does not prove them. The module
`Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforwardProof` proves the
third. The module
`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceReduction` proves that
the conjunction `CondensedGeometricFiberFrobeniusSequenceInputStatement` of the first two is
equivalent to `CondensedGeometricFiberFrobeniusSequenceStatement`: one direction by dévissage
along a stratification, the other because the two inputs are special cases of that statement.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The Frobenius sequence of module objects over `Λ = Profinite.padicAlgClRingObj ℓ` along the
geometric fibre `p : X̄ ⟶ X₀` of `f : X₀ ⟶ Spec k`: `M` satisfies it if the unit
`M ⟶ G₀ (J₀ M)` of `geometricFiberWeilLowerStarAdjunction Λ f` is an isomorphism, `ψ_M - 1` is an
epimorphism for the Frobenius automorphism `ψ_M` of `p_* p^* M`, and `p^* M` is `p_*`-acyclic
(`Langlands.IsoAlgebra.frobeniusSequence` for `p^* ⊣ p_*` and
`geometricFiberProjLowerStarFrobeniusIso Λ f`). -/
abbrev condensedFrobeniusSequence {k : Type u} [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (.of k)) :
    ObjectProperty (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X₀)) :=
  IsoAlgebra.frobeniusSequence
    (geometricFiberProjLowerStarFrobeniusIso (Profinite.padicAlgClRingObj ℓ) f)
    (upperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) f.geometricFiberProj)

/-- For a commutative condensed ring `Λ`, the property `Langlands.IsoAlgebra.frobeniusSequence`
for `p^* ⊣ p_*` and `geometricFiberProjLowerStarFrobeniusIso Λ f` is the conjunction of the three
items of `CondensedGeometricFiberFrobeniusSequenceStatement`: the unit of
`geometricFiberWeilLowerStarAdjunction Λ f` is an isomorphism at `M`, `ψ_M - 1` is an
epimorphism, and `p^* M` is `p_*`-acyclic. -/
theorem frobeniusSequence_geometricFiberProj_iff
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {k : Type u} [Field k] [Finite k] {X₀ : Scheme.{u}} (f : X₀ ⟶ Spec (.of k))
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₀) Ab.{u + 1})
      (condensedRingObj Λ X₀)) :
    IsoAlgebra.frobeniusSequence (geometricFiberProjLowerStarFrobeniusIso Λ f)
        (upperStarLowerStarAdjunction Λ f.geometricFiberProj) M ↔
      Langlands.Adjunction.unitIsoLocus (geometricFiberWeilLowerStarAdjunction Λ f) M ∧
        IsoAlgebra.TransportAutSubIdEpi (geometricFiberProjLowerStarFrobeniusIso Λ f)
          (upperStarLowerStarAdjunction Λ f.geometricFiberProj)
          ((geometricFiberWeilLowerStar Λ f).obj M) ∧
        (lowerStar Λ f.geometricFiberProj).rightAcyclic
          ((upperStar Λ f.geometricFiberProj).obj M) :=
  Iff.rfl

/-- **Locally finitely presented sheaves.** For every finite field `k`, prime `ℓ ≠ char k` and
separated `k`-scheme `X` of finite type, every pro-étale locally finitely presented module object
`M` over `Λ_X` (`Λ = Profinite.padicAlgClRingObj ℓ`) has an exact Frobenius sequence
`0 ⟶ M ⟶ p_* p^* M ⟶ p_* p^* M ⟶ 0` (second map `ψ_M - 1`) and `p^* M` is `p_*`-acyclic. -/
def CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left)),
    IsLocallyFinitelyPresented (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left) M →
      condensedFrobeniusSequence ℓ X.hom M

/-- **Extension by zero.** For every finite field `k`, prime `ℓ ≠ char k`, separated `k`-scheme
`X` of finite type and open `U` of `X`, if a constructible module object `N` over `Λ_U` satisfies
`condensedFrobeniusSequence` along `U ⟶ X ⟶ Spec k`, then its extension by zero `(U.ι)_! N`
satisfies it along `X ⟶ Spec k`. -/
def CondensedFrobeniusSequenceOpenExtensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (U : X.left.Opens)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U)),
    IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) U) N →
      condensedFrobeniusSequence ℓ (U.ι ≫ X.hom) N →
        condensedFrobeniusSequence ℓ X.hom
          ((U.ι)_!open⟦Profinite.padicAlgClRingObj ℓ⟧.obj N)

/-- **Closed pushforward.** For every finite field `k`, prime `ℓ ≠ char k`, separated `k`-scheme
`X` of finite type and closed immersion `i : Z ⟶ X`, if a constructible module object `N` over
`Λ_Z` satisfies `condensedFrobeniusSequence` along `Z ⟶ X ⟶ Spec k`, then its pushforward `i_* N`
satisfies it along `X ⟶ Spec k`. -/
def CondensedFrobeniusSequenceClosedPushforwardStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (Z : Scheme.{u}) (i : Z ⟶ X.left) [IsClosedImmersion i]
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)),
    IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z) N →
      condensedFrobeniusSequence ℓ (i ≫ X.hom) N →
        condensedFrobeniusSequence ℓ X.hom ((i)_*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N)

/-- The two remaining inputs of the Frobenius sequence of constructible sheaves: locally finitely
presented sheaves and extension by zero. -/
def CondensedGeometricFiberFrobeniusSequenceInputStatement : Prop :=
  CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement.{u} ∧
    CondensedFrobeniusSequenceOpenExtensionStatement.{u}

end Langlands.Henniart.Laumon
