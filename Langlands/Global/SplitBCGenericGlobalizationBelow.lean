import Langlands.Global.SplitBCGenericGlobalizationStatement

/-! # Generic globalization in strictly lower standard degree -/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.ClassicalMatrixModel

/-- The part of generic globalization used for residual classical factors in a
proper Levi. Only the given field, family and standard degrees below `bound` occur. -/
def SplitBCGenericGlobalizationBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (b : SplitBC.Family) (bound : ℕ) : Prop :=
  ∀ n : ℕ, standardDegree b n < bound →
  ∀ (V : Type w) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SplitBC.points b n F.Carrier) V)
    [MeasurableSpace
      (SplitBC.points b n F.Carrier ⧸ Subgroup.center (SplitBC.points b n F.Carrier))]
    [BorelSpace
      (SplitBC.points b n F.Carrier ⧸ Subgroup.center (SplitBC.points b n F.Carrier))]
    (ν : Measure
      (SplitBC.points b n F.Carrier ⧸ Subgroup.center (SplitBC.points b n F.Carrier)))
    [ν.IsHaarMeasure],
    π.IsIrreducible → IsSquareIntegrableModCenter π ν →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (u : FinitePlace K)
      (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
      (heu' : Continuous eu.symm),
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b n)
        (hi : Function.Injective (characterRestrict i))
        [(characterRestrict i).range.FiniteIndex]
        (I : Type u) [Fintype I]
        (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
        [(Measure.haar : Measure (normOneSubgroup K (splitBC K b n))).IsMulRightInvariant],
      ∃ (P : Submodule ℂ (QuotientL2 K (splitBC K b n) T i
          (positiveRationalQuotientHaarMeasure K (splitBC K b n) T i)))
        (Tu : V →ₗ[ℂ] P),
        IsDiscreteGlobalization K b n T i hi I e hc u F eu heu heu' π P Tu ∧
        ∀ D : ∀ m : ℕ, GeneralLinearCuspidalData K m,
          ∃ (r : ℕ) (N : Fin r → ℕ) (Pc : ∀ j, Submodule ℂ (D (N j)).space),
            IsGenericGlobalParameter K b n T i hi I e hc u P D r N Pc ∧
            ∀ j, ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
              (σ : Representation ℂ (GeneralLinear (N j) F.Carrier) W) (Tj : W →ₗ[ℂ] Pc j),
              σ.IsIrreducible ∧ Langlands.IsAdmissible σ ∧ Tj ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) F.Carrier) (y : W),
                (Tj (σ g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) u
                    (Matrix.GeneralLinearGroup.map eu.toRingHom g)) (Tj y)

/-- Restrict the unrestricted globalization assertion to the residual degrees. -/
theorem splitBCGenericGlobalizationBelow_of_statement
    (h : SplitBCGenericGlobalizationStatement.{u,w})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (bound : ℕ) :
    SplitBCGenericGlobalizationBelow.{u,w} F b bound :=
  fun n _ => h p F b n

end Langlands.Global.ClassicalMatrixModel
