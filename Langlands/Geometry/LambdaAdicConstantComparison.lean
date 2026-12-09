import Langlands.Geometry.LambdaAdicComparison
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import WeilConjectures.CategoryTheory.RingObjects.Condensed.BaseCoefficientCondensedIdentification

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory Opposite
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz
open scoped MonoidalCategory

universe u wX wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (ℓ : ℕ) [Fact ℓ.Prime]

local instance : IsLocalRing (ULift.{u} ℤ_[ℓ]) :=
  ULift.ringEquiv.symm.isLocalRing

noncomputable local instance : Algebra (ULift.{u} ℤ_[ℓ]) (ULift.{u} ℚ_[ℓ]) :=
  letI : Algebra (ULift.{u} ℤ_[ℓ]) ℚ_[ℓ] := ULift.algebra' ℤ_[ℓ] ℚ_[ℓ]
  ULift.algebra

/-- The base coefficient presentation, with lifts to the universe of the étale scheme. -/
noncomputable def baseCoefficientPresentation :
    CoefficientPresentation ℓ (ULift.{u} ℤ_[ℓ]) (ULift.{u} ℚ_[ℓ]) :=
  let h := Profinite.base_coefficient_condensed_identification.{u} ℓ
  { stage := ⟨⊥, inferInstance⟩
    integerEquiv := ULift.ringEquiv.trans h.choose_spec.choose
    fieldEquiv := ULift.ringEquiv.trans h.choose
    commutes := by
      ext x
      apply congrArg ((⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)).subtype)
      change h.choose.toRingHom (algebraMap ℤ_[ℓ] ℚ_[ℓ] x.down) =
        ↑(h.choose_spec.choose.toRingHom x.down)
      calc
        _ = algebraMap ℚ_[ℓ] _ (algebraMap ℤ_[ℓ] ℚ_[ℓ] x.down) :=
          RingHom.congr_fun h.choose_spec.choose_spec.1 _
        _ = ↑(ProEtale.padicIntToIntegers ℓ (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) x.down) :=
          rfl
        _ = _ := congrArg Subtype.val (RingHom.congr_fun h.choose_spec.choose_spec.2.1 _).symm }

/-- On the base stage the resulting embedding is the given p-adic scalar map. -/
theorem baseCoefficientPresentation_embedding :
    (baseCoefficientPresentation.{u} ℓ).embedding =
      (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp ULift.ringEquiv.toRingHom := by
  let h := Profinite.base_coefficient_condensed_identification.{u} ℓ
  ext x
  change (↑(h.choose.toRingHom x.down) : PadicAlgCl ℓ) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) x.down
  rw [h.choose_spec.choose_spec.1]
  rfl

/-- The constant reduction system with coefficients in a local ring. -/
noncomputable def constantReductionSystem (X : Scheme.{u}) (R : Type u) [CommRing R] [IsLocalRing R] :
    ℕᵒᵖ ⥤ ModuleSheaf X R :=
  -- Use the affine étale site sheafification in the coefficient universe of `ModuleSheaf`.
  letI : HasSheafify X.smallEtaleTopology (ModuleCat.{u} R) :=
    Scheme.instHasSheafifyEtaleSmallEtaleTopology
  let I := IsLocalRing.maximalIdeal R
  let quotients : ℕᵒᵖ ⥤ ModuleCat.{u} R :=
    Functor.ofOpSequence (X := fun n => ModuleCat.of.{u} R (R ⧸ I ^ (n + 1)))
      (fun n => ModuleCat.ofHom (Ideal.Quotient.factorₐ R (I := I ^ (n + 2)) (J := I ^ (n + 1))
        (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))).toLinearMap)
  quotients ⋙ CategoryTheory.constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)

/-- The reductions of the constant `ℤ_[ℓ]`-sheaf, with the quotient transitions. -/
noncomputable abbrev constantSystem (X : Scheme.{u}) : ℕᵒᵖ ⥤ ModuleSheaf X (ULift.{u} ℤ_[ℓ]) :=
  constantReductionSystem X (ULift.{u} ℤ_[ℓ])

section Comparison

variable (Ω : Type u) [Field Ω] [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

/-- The constant tower belongs to the domain of the same comparison and realizes to the unit. -/
structure ConstantComparisonData where
  comparison : ComparisonData.{u, wX, wY, wR} (baseCoefficientPresentation ℓ) (Ω := Ω)
  lisse (X : Scheme.{u}) : IsLisseReductionSystem (constantSystem ℓ X)
  unitIso (X : SeparatedFiniteType Ω) :
    (comparison.realization.realize X).obj ⟨constantSystem ℓ X.base.left, lisse X.base.left⟩ ≅
      𝟙_ (Realized ℓ X.base.left)

variable {Ω ℓ} in
/-- On a proper scheme the constant reduction tower computes the cohomology of the coefficient unit. -/
noncomputable def ConstantComparisonData.cohomologyUnitIso
    (D : ConstantComparisonData.{u, wX, wY, wR} ℓ Ω) (X : SeparatedFiniteType Ω)
    [IsProper X.base.hom] (i : ℕ) :
    (etaleCohomology (baseCoefficientPresentation ℓ) X.base.left i).obj
      ⟨constantSystem ℓ X.base.left, D.lisse X.base.left⟩ ≅
      (proEtaleCohomology ℓ X i).obj (𝟙_ (Realized ℓ X.base.left)) :=
  (D.comparison.cohomologyIso X i).app _ ≪≫ (proEtaleCohomology ℓ X i).mapIso (D.unitIso X)

-- Use the localization of the package's ordinary derived pullback at a geometric point.
noncomputable local instance (priority := 30000) constantStalkDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    [CategoryTheory.MonObj R] [CategoryTheory.IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

variable {Ω ℓ} in
/-- At a separably closed point the stalk of the constant tower is the scalar module in degree
zero, with the package's normalization by the identity of the point unit. -/
noncomputable def ConstantComparisonData.stalkUnitIso
    (D : ConstantComparisonData.{u, wX, wY, wR} ℓ Ω) (X : SeparatedFiniteType Ω)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] [Fact (ringChar Ω' ≠ ℓ)]
    (x : Spec (.of Ω') ⟶ X.base.left) :
    (etaleStalk (baseCoefficientPresentation ℓ) x).obj
      ⟨constantSystem ℓ X.base.left, D.lisse X.base.left⟩ ≅
      ModuleCat.of (PadicAlgCl ℓ) (ULift.{u + 1} (PadicAlgCl ℓ)) :=
  (D.comparison.stalkIso X x).app _ ≪≫ (proEtaleStalk ℓ x 0).mapIso (D.unitIso X) ≪≫
    (gradedHom ℓ Ω' 0).mapIso (leftDerivedUpperStarUnitIso (Profinite.padicAlgClRingObj ℓ) x) ≪≫
    (gradedHom ℓ Ω' 0).mapIso ((shiftFunctorZero _ ℤ).app _).symm ≪≫
    (ULift.moduleEquiv.trans (shiftedUnitEquiv ℓ Ω' 0)).toModuleIso.symm

end Comparison

/-- The comparison specialized to the reduction system of the constant `ℤ_[ℓ]`-sheaf. -/
def ConstantLambdaAdicComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ringChar k ≠ ℓ),
    letI : Fact (ringChar Ω).Prime :=
      ⟨Algebra.ringChar_eq k Ω ▸ FiniteField.ringChar_prime k⟩
    letI : Fact (ringChar Ω ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k Ω ▸ hℓ⟩
    Nonempty (ConstantComparisonData.{u, wX, wY, wR} ℓ Ω)

end Langlands.Geometry.LambdaAdicRealization
