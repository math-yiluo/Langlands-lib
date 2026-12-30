import Langlands.Global.EvenOrthogonalGenericGlobalizationStatement

/-! # Lower-degree globalization for even special orthogonal groups -/

noncomputable section

universe u w uP uA

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.EvenOrthogonalGroupScheme

/-- Generic globalization at a fixed local field and discriminant, restricted to
standard degrees below `bound`. The split binary torus is excluded. -/
def EvenOrthogonalGenericGlobalizationBelow {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (du : F.Carrierˣ) (bound : ℕ) : Prop :=
  ∀ m : ℕ, 2 * m + 2 < bound →
  ∀ (V : Type w) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (EvenOrthogonal.MatrixModel.points m du) V)
    [MeasurableSpace (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du))]
    [BorelSpace (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du))]
    (ν : Measure (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du)))
    [ν.IsHaarMeasure],
    (m = 0 → ¬ IsSquare du.val) → π.IsIrreducible → IsSquareIntegrableModCenter π ν →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (u : FinitePlace K)
      (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
      (heu' : Continuous eu.symm) (d : Kˣ) (a : F.Carrierˣ)
      (hd : eu ↑(du * a ^ 2) = algebraMap K (placeCompletion K (.inr u)) d)
      (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v))),
      (∀ v : FinitePlace K, v ≠ u → IsPlaceSpecialMaximalCompact m d v (Kf v)) ∧
      {v : FinitePlace K | Kf v ≠ integralSubgroup K m d v}.Finite ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K m d)
        (hi : Function.Injective (characterRestrict i))
        [(characterRestrict i).range.FiniteIndex]
        (I : Type u) [Fintype I]
        (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
        [(Measure.haar : Measure (normOneSubgroup K (evenSO K m d))).IsMulRightInvariant],
      ∃ (P : Submodule ℂ (QuotientL2 K (evenSO K m d) T i
          (positiveRationalQuotientHaarMeasure K (evenSO K m d) T i)))
        (Tu : V →ₗ[ℂ] P),
        IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu ∧
        ∀ D : ∀ n : ℕ, GeneralLinearCuspidalData K n,
          ∃ (r : ℕ) (N : Fin r → ℕ) (Pc : ∀ j, Submodule ℂ (D (N j)).space),
            IsGenericGlobalParameter.{u, w, uP, uA} K m d T i hi I e hc u Kf P D r N Pc ∧
            ∀ j, ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
              (σ : Representation ℂ (GeneralLinear (N j) F.Carrier) W) (Tj : W →ₗ[ℂ] Pc j),
              σ.IsIrreducible ∧ Langlands.IsAdmissible σ ∧ Tj ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) F.Carrier) (y : W),
                (Tj (σ g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) u
                    (Matrix.GeneralLinearGroup.map eu.toRingHom g)) (Tj y)

-- Keep the scheme presentation folded when comparing the two quantified types.
attribute [local irreducible] CategoryTheory.Functor.mapGrp in
/-- Specialize the generic globalization statement to the indicated standard degrees. -/
theorem evenOrthogonalGenericGlobalizationBelow_of_statement
    (h : EvenOrthogonalGenericGlobalizationStatement.{u,w,uP,uA})
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (du : F.Carrierˣ) (bound : ℕ) :
    EvenOrthogonalGenericGlobalizationBelow.{u,w,uP,uA} F du bound :=
  fun m _ => h p F m du

end Langlands.Global.EvenOrthogonalGroupScheme
