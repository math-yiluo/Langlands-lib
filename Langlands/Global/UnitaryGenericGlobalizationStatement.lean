import Langlands.Global.UnitaryGenericParameter
import Langlands.Representation.Smooth.Definitions

/-!
# Generic globalization for quasi-split unitary groups

Mok's Lemma 3.3.2 with the untwisted standard lift. The cuspidal
summands are over the quadratic field and their local components
at the distinguished place act on general linear groups over `E`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.UnitaryMatrixModel

attribute [local instance] SplitBC.padic_charZero

open _root_.Langlands.Global.AdelicFunctoriality


/-- Globalize a discrete series with standard level away from the chosen
place and a generic standard lift with spherical matching there. -/
def UnitaryGenericGlobalizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F E : PadicField.{u} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : SplitBC.Family) (n : ℕ)
    (V : Type w) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (QuasiSplitUnitary.points F E b n) V)
    [MeasurableSpace (QuasiSplitUnitary.points F E b n ⧸
      Subgroup.center (QuasiSplitUnitary.points F E b n))]
    [BorelSpace (QuasiSplitUnitary.points F E b n ⧸
      Subgroup.center (QuasiSplitUnitary.points F E b n))]
    (ν : Measure (QuasiSplitUnitary.points F E b n ⧸
      Subgroup.center (QuasiSplitUnitary.points F E b n)))
    [ν.IsHaarMeasure],
    π.IsIrreducible → IsSquareIntegrableModCenter π ν →
    ∃ (K L : Type u) (_ : Field K) (_ : NumberField K) (_ : Field L) (_ : NumberField L)
      (_ : Algebra K L) (_ : NumberField.IsTotallyReal K) (_ : NumberField.IsTotallyComplex L)
      (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L) (_ : σ ≠ 1)
      (u : FinitePlace K) (eu : F.Carrier ≃+* placeCompletion K (.inr u))
      (heu : Continuous eu) (heu' : Continuous eu.symm) (z : FinitePlacesAbove L u)
      (ez : E.Carrier ≃+* placeCompletion L (.inr z.val)) (B : Module.Basis (Fin 2) F.Carrier E.Carrier)
      (h : IsFieldAt β σ (.inr u) eu z ez B (QuasiSplitUnitary.conjugation F E))
      (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (signedGroup β σ b n) (.inr v))),
      (∀ v : FinitePlace K, v ≠ u → IsStandardHyperspecial β σ b n v (Kf v)) ∧
      {v : FinitePlace K | Kf v ≠ integralSubgroup β σ (SplitBC.size b n) v}.Finite ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ signedGroup β σ b n)
        (hi : Function.Injective (characterRestrict i))
        [(characterRestrict i).range.FiniteIndex]
        (I : Type u) [Fintype I]
        (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
        [(Measure.haar : Measure (normOneSubgroup K (signedGroup β σ b n))).IsMulRightInvariant],
      ∃ (P : Submodule ℂ (QuotientL2 K (signedGroup β σ b n) T i
          (positiveRationalQuotientHaarMeasure K (signedGroup β σ b n) T i)))
        (Tu : V →ₗ[ℂ] P),
        IsDiscreteGlobalization β σ b n T i hi I e hc u F E eu heu heu' z ez B h Kf π P Tu ∧
        ∀ D : ∀ m : ℕ, GeneralLinearCuspidalData L m,
          ∃ (r : ℕ) (N : Fin r → ℕ) (Pc : ∀ j, Submodule ℂ (D (N j)).space),
            IsGenericGlobalParameter β σ b n T i hi I e hc u P D r N Pc ∧
            ∀ j, ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
              (τ : Representation ℂ (GeneralLinear (N j) E.Carrier) W) (Tj : W →ₗ[ℂ] Pc j),
              τ.IsIrreducible ∧ Langlands.IsAdmissible τ ∧ Tj ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) E.Carrier) (y : W),
                (Tj (τ g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion L (N j) z.val
                    (Matrix.GeneralLinearGroup.map ez.toRingHom g)) (Tj y)

end Langlands.Global.UnitaryMatrixModel
