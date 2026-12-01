import Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift
import Langlands.Cohomology.EtaleFiniteness.SepClosedConstant
import Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement
import Langlands.Cohomology.EtaleFiniteness.ModuleAbelianStatement

/-!
# Finiteness of étale cohomology of proper schemes, from its constant case

`Langlands.Cohomology.ProperEtaleFinitenessStatement f R` asserts that for a proper morphism
`f : X ⟶ Spec K` with `K` separably closed, every finite locally constant sheaf of `R`-modules on
the small étale site of `X` has finite étale cohomology groups (SGA 4, Exposé XIV,
Corollaire 1.2, in the finite locally constant case). This module reduces it to two inputs:

- the comparison `Langlands.Cohomology.EtaleModuleAbelianCohomologyStatement` of the cohomology
  of a sheaf of `R`-modules with the abelian sheaf cohomology of its underlying abelian sheaf
  (Stacks Project, Tag 03FD);
- finiteness of the étale cohomology of the constant sheaves `ℤ/ℓ`, `ℓ` prime, on schemes
  proper over algebraically closed fields, which is the conjunction of
  `Langlands.Cohomology.ProperConstantPrimeEtaleFinitenessStatement` (`ℓ` invertible in the
  field) and `Langlands.Cohomology.ProperConstantCharEtaleFinitenessStatement` (`ℓ` the
  characteristic).

The reduction: the underlying abelian sheaf of a finite locally constant sheaf of `R`-modules is
that of a constructible sheaf of `ℤ/N`-modules (`exists_isConstructibleSheaf_moduleLiftSheaf`);
constructible sheaves on proper schemes have finite cohomology once finite constant sheaves do
(`finite_H_sheafForget₂_of_isConstructibleSheaf`); finite constant sheaves reduce to `ℤ/ℓ`
(`finite_H_constantSheaf_of_finite_H_constantZMod`); and a separably closed base field reduces
to its algebraic closure (`finite_H_constantZMod_of_isSepClosed`).

## Main statements

- `Langlands.Cohomology.properEtaleFiniteness_of_comparison_of_constantZMod`: the target for one
  `f` and `R` from the comparison for `X` and `R` and from finiteness for `ℤ/ℓ`.
- `Langlands.Cohomology.properEtaleFiniteness_of_statements`: the target from the three
  statements, each quantified over all its parameters in universe `u`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Langlands.Geometry

universe u

set_option autoImplicit false

namespace Langlands.Cohomology

/-- **Finiteness for finite locally constant sheaves of modules, from the comparison with
abelian sheaf cohomology and the constant case.** Let `f : X ⟶ Spec K` be proper with `K`
separably closed and let `R` be a commutative ring. Assume `hcomp`, the comparison of the
cohomology of sheaves of `R`-modules on `X` with the abelian sheaf cohomology of their
underlying abelian sheaves (the proposition `EtaleModuleAbelianCohomologyStatement X R`, written
out), and `hconst`, finiteness of the étale cohomology of the constant sheaves `ℤ/ℓ`, `ℓ` prime,
on all schemes proper over algebraically closed fields. Then
`ProperEtaleFinitenessStatement f R` holds. -/
theorem properEtaleFiniteness_of_comparison_of_constantZMod
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] (R : Type u) [CommRing R]
    (hcomp : ∀ (T : EtaleDerivedSections.ModuleSheaf X R)
      (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
      Nonempty (G.obj ≅ T.obj ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}) →
      ∀ q : ℕ, Nonempty ((EtaleDerivedSections.cohomology X R q).obj T ≃+ Sheaf.H G q))
    (hconst : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)),
      IsProper g → ∀ ℓ : ℕ, ℓ.Prime → ∀ q : ℕ, Finite (Sheaf.H (Y.constantZMod ℓ) q)) :
    ProperEtaleFinitenessStatement f R := by
  intro T hT q
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨N, _, C, hC, ⟨eC⟩⟩ := exists_isConstructibleSheaf_moduleLiftSheaf T hT
  obtain ⟨φ⟩ := hcomp T (moduleLiftSheaf T) ⟨Iso.refl _⟩ q
  have hA : ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of K)), IsProper g →
      ∀ (A : AddCommGrpCat.{u + 1}), Finite A → ∀ q : ℕ,
        Finite (Sheaf.H ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A) q) :=
    fun Y g hg A hfin q ↦
      have : IsProper g := hg
      finite_H_constantSheaf_of_finite_H_constantZMod
        (fun ℓ hℓ q ↦ finite_H_constantZMod_of_isSepClosed hconst g ℓ hℓ q) q A hfin
  have : Finite (ULift.{u + 1} (ZMod N)) := Finite.of_equiv _ Equiv.ulift.symm
  have := finite_H_of_iso eC q
    (finite_H_sheafForget₂_of_isConstructibleSheaf hA (ULift.{u + 1} (ZMod N)) f q C)
  exact Finite.of_equiv _ φ.symm.toEquiv

/-- Finiteness of the étale cohomology of `ℤ/ℓ` for every prime `ℓ` on every scheme proper over
an algebraically closed field, from the two constant statements: if `ℓ` is invertible in the
field, `ProperConstantPrimeEtaleFinitenessStatement` applies; otherwise `ℓ` is the
characteristic and `ProperConstantCharEtaleFinitenessStatement` applies. -/
theorem finite_H_constantZMod_of_statements
    (hprime : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of k)) [IsProper g] (ℓ : ℕ) [Fact ℓ.Prime],
      ProperConstantPrimeEtaleFinitenessStatement g ℓ)
    (hchar : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of k)) [IsProper g] (p : ℕ) [Fact p.Prime] [CharP k p],
      ProperConstantCharEtaleFinitenessStatement g p)
    (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k))
    (hg : IsProper g) (ℓ : ℕ) (hℓ : ℓ.Prime) (q : ℕ) :
    Finite (Sheaf.H (Y.constantZMod ℓ) q) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases h : (ℓ : k) = 0
  · have : CharP k ℓ := (CharP.charP_iff_prime_eq_zero hℓ).2 h
    exact hchar k Y g ℓ q
  · exact hprime k Y g ℓ h q

/-- **Finiteness for finite locally constant sheaves of modules on proper schemes, from three
statements.** If the comparison `EtaleModuleAbelianCohomologyStatement X R` holds for all
quasi-compact quasi-separated `X` and all `R`, and the statements
`ProperConstantPrimeEtaleFinitenessStatement` and `ProperConstantCharEtaleFinitenessStatement`
hold for all proper schemes over algebraically closed fields, all in universe `u`, then
`ProperEtaleFinitenessStatement f R` holds for every proper `f : X ⟶ Spec K` with `K`
separably closed and every commutative ring `R`. -/
theorem properEtaleFiniteness_of_statements
    (hcomp : ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (R : Type u)
      [CommRing R], EtaleModuleAbelianCohomologyStatement X R)
    (hprime : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of k)) [IsProper g] (ℓ : ℕ) [Fact ℓ.Prime],
      ProperConstantPrimeEtaleFinitenessStatement g ℓ)
    (hchar : ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Scheme.{u})
      (g : Y ⟶ Spec (.of k)) [IsProper g] (p : ℕ) [Fact p.Prime] [CharP k p],
      ProperConstantCharEtaleFinitenessStatement g p)
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsProper f] (R : Type u) [CommRing R] : ProperEtaleFinitenessStatement f R := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  exact properEtaleFiniteness_of_comparison_of_constantZMod f R (hcomp X R)
    (finite_H_constantZMod_of_statements hprime hchar)

end Langlands.Cohomology
