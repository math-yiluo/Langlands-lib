import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs
import Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforwardProof
import Langlands.AlgebraicGeometry.CondensedOpenClosedDevissage
import WeilConjectures.AlgebraicGeometry.ProEtaleModuleLfpImmersionTransport
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Constructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralLisseDerivedAux
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UniformExtBoundPadicAlgCl
import WeilConjectures.AlgebraicGeometry.ProEtaleModuleConstructibleExtensionByZero

/-! # The Frobenius sequence of constructible sheaves from its three inputs

`condensedGeometricFiberFrobeniusSequenceInputs_iff` proves that
`CondensedGeometricFiberFrobeniusSequenceStatement` is equivalent to the conjunction
`CondensedGeometricFiberFrobeniusSequenceInputStatement` of its two remaining inputs, for locally
finitely presented module objects and for extension by zero. The third input, closed
pushforward, is `condensedFrobeniusSequenceClosedPushforward`.

* Inputs imply the statement (`condensedGeometricFiberFrobeniusSequence_of_inputs`). The
  property `condensedFrobeniusSequence` contains zero and is closed under isomorphisms and
  extensions (`Langlands.IsoAlgebra.frobeniusSequence`). A constructible `M` is therefore
  reduced, by `Langlands.CondensedDevissage.prop_of_stratification_lowerStar`, to the sheaves
  `(W.ι)_! κ_* (κ ≫ W.ι)^* M` for closed immersions `κ : Z ⟶ W` into opens `W`, with image in a
  stratum on which `M` is locally finitely presented. Then `(κ ≫ W.ι)^* M` is locally
  finitely presented (weil-conjectures' `localFinitePresentation_upperStar_of_range_subset`).
  The locally finitely presented input, the closed-pushforward input and the open-extension
  input then apply in turn.
* The statement implies the inputs (`condensedGeometricFiberFrobeniusSequenceInputs_of_statement`).
  Locally finitely presented module objects are constructible, and extension by zero along a
  quasi-compact open immersion preserves constructibility.

The passage between `condensedFrobeniusSequence` and the three items of the statement goes
through `frobeniusSequence_geometricFiberProj_iff`, which is stated for an arbitrary
commutative condensed ring `Λ`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The graded pieces.** Assume the three inputs. Let `X` be a separated `k`-scheme of finite
type, `W` an open of `X`, `κ : Z ⟶ W` a closed immersion and `M` a module object over `Λ_X` whose
pullback `(κ ≫ W.ι)^* M` to `Z` is pro-étale locally finitely presented. Then
`(W.ι)_! κ_* (κ ≫ W.ι)^* M` satisfies `condensedFrobeniusSequence` along `X ⟶ Spec k`. -/
theorem condensedFrobeniusSequence_lowerShriek_lowerStar_upperStar
    (hlf : CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement.{u})
    (hopen : CondensedFrobeniusSequenceOpenExtensionStatement.{u})
    (hclosed : CondensedFrobeniusSequenceClosedPushforwardStatement.{u})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
    (W : X.left.Opens) (Z : Scheme.{u}) (κ : Z ⟶ W) [IsClosedImmersion κ]
    (hN : IsLocallyFinitelyPresented (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Z)
      ((κ ≫ W.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M)) :
    condensedFrobeniusSequence ℓ X.hom
      ((W.ι)_!open⟦Profinite.padicAlgClRingObj ℓ⟧.obj
        ((κ)_*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
          ((κ ≫ W.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M))) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have : QuasiCompact W.ι := inferInstance
  have : LocallyOfFiniteType (Over.mk (W.ι ≫ X.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X.hom))
  have : QuasiCompact (Over.mk (W.ι ≫ X.hom)).hom :=
    inferInstanceAs (QuasiCompact (W.ι ≫ X.hom))
  have : IsSeparated (Over.mk (W.ι ≫ X.hom)).hom :=
    inferInstanceAs (IsSeparated (W.ι ≫ X.hom))
  have : LocallyOfFiniteType (Over.mk (κ ≫ W.ι ≫ X.hom)).hom :=
    inferInstanceAs (LocallyOfFiniteType (κ ≫ W.ι ≫ X.hom))
  have : QuasiCompact (Over.mk (κ ≫ W.ι ≫ X.hom)).hom :=
    inferInstanceAs (QuasiCompact (κ ≫ W.ι ≫ X.hom))
  have : IsSeparated (Over.mk (κ ≫ W.ι ≫ X.hom)).hom :=
    inferInstanceAs (IsSeparated (κ ≫ W.ι ≫ X.hom))
  have hNc := isConstructibleModuleObject_of_isLocallyFinitelyPresented hN
  have h₁ : condensedFrobeniusSequence ℓ (κ ≫ W.ι ≫ X.hom)
      ((κ ≫ W.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) :=
    hlf k ℓ (Over.mk (κ ≫ W.ι ≫ X.hom)) _ hN
  have h₂ : condensedFrobeniusSequence ℓ (W.ι ≫ X.hom)
      ((κ)_*⟦Profinite.padicAlgClRingObj ℓ⟧.obj
        ((κ ≫ W.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M)) :=
    hclosed k ℓ (Over.mk (W.ι ≫ X.hom)) Z κ _ hNc h₁
  exact hopen k ℓ X W _
    (isConstructibleModuleObject_lowerStar_of_isClosedImmersion _ κ hNc) h₂

/-- **Dévissage.** Assume the three inputs. Every constructible module object `M` over `Λ_X` on a
separated `k`-scheme `X` of finite type satisfies `condensedFrobeniusSequence` along
`X ⟶ Spec k`. -/
theorem condensedFrobeniusSequence_of_isConstructibleModuleObject
    (hlf : CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement.{u})
    (hopen : CondensedFrobeniusSequenceOpenExtensionStatement.{u})
    (hclosed : CondensedFrobeniusSequenceClosedPushforwardStatement.{u})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X.left) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left))
    (hM : IsConstructibleModuleObject (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left)
      M) :
    condensedFrobeniusSequence ℓ X.hom M := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  obtain ⟨S, hS⟩ := hM
  refine Langlands.CondensedDevissage.prop_of_stratification_lowerStar
    (Profinite.padicAlgClRingObj ℓ) X.left (condensedFrobeniusSequence ℓ X.hom) M S
    fun W Z κ _ a hr ↦ ?_
  exact condensedFrobeniusSequence_lowerShriek_lowerStar_upperStar hlf hopen hclosed k ℓ X M W Z κ
    ((isLocallyFinitelyPresented_mapMod_iff _ _ M).1
      (localFinitePresentation_upperStar_of_range_subset (S.immersion a) (κ ≫ W.ι)
        (by rw [S.range_immersion]; exact hr) _ M (hS a)))

/-- **Dévissage.** `CondensedGeometricFiberFrobeniusSequenceStatement` follows from its two
remaining inputs, the closed-pushforward input being
`condensedFrobeniusSequenceClosedPushforward`. -/
theorem condensedGeometricFiberFrobeniusSequence_of_inputs
    (h : CondensedGeometricFiberFrobeniusSequenceInputStatement.{u}) :
    CondensedGeometricFiberFrobeniusSequenceStatement.{u} := by
  obtain ⟨hlf, hopen⟩ := h
  intro k _ _ ℓ _ _ X _ _ _ M hM
  exact (frobeniusSequence_geometricFiberProj_iff _ X.hom M).1
    (condensedFrobeniusSequence_of_isConstructibleModuleObject hlf hopen
      condensedFrobeniusSequenceClosedPushforward k ℓ X M hM)

/-- **Converse.** The two inputs follow from `CondensedGeometricFiberFrobeniusSequenceStatement`,
since locally finitely presented module objects are constructible and extension by zero along a
quasi-compact open immersion preserves constructibility. -/
theorem condensedGeometricFiberFrobeniusSequenceInputs_of_statement
    (h : CondensedGeometricFiberFrobeniusSequenceStatement.{u}) :
    CondensedGeometricFiberFrobeniusSequenceInputStatement.{u} := by
  refine ⟨fun k _ _ ℓ _ _ X _ _ _ M hM ↦ ?_, fun k _ _ ℓ _ _ X _ _ _ U N hN _ ↦ ?_⟩
  · exact (frobeniusSequence_geometricFiberProj_iff _ X.hom M).2
      (h k ℓ X M (isConstructibleModuleObject_of_isLocallyFinitelyPresented hM))
  · have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
    have : IsNoetherian X.left := {}
    have : QuasiCompact U.ι := inferInstance
    exact (frobeniusSequence_geometricFiberProj_iff _ X.hom _).2
      (h k ℓ X _ (isConstructibleModuleObject_openImmersionLowerShriek _ U.ι N hN))

/-- `CondensedGeometricFiberFrobeniusSequenceStatement` is equivalent to the conjunction of its
two remaining inputs. -/
theorem condensedGeometricFiberFrobeniusSequenceInputs_iff :
    CondensedGeometricFiberFrobeniusSequenceInputStatement.{u} ↔
      CondensedGeometricFiberFrobeniusSequenceStatement.{u} :=
  ⟨condensedGeometricFiberFrobeniusSequence_of_inputs,
    condensedGeometricFiberFrobeniusSequenceInputs_of_statement⟩

end Langlands.Henniart.Laumon
