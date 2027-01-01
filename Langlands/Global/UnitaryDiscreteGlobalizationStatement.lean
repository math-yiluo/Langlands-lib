import Langlands.Global.UnitaryStandardCompact
import Langlands.Automorphic.GroupSchemeQuotientL2
import Langlands.Global.AdelicLocalInclusion
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-!
# Globalizing discrete series of a quasi-split unitary group

The distinguished finite place has a prescribed quadratic field extension.
At every other finite place use the standard hyperspecial level.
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

/-- Signed unitary scheme indexed by the parity and the number of hyperbolic pairs. -/
abbrev signedGroup {K L : Type u} [Field K] [Field L] [Algebra K L]
    (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L) (b : SplitBC.Family) (n : ℕ) :=
  groupScheme β σ (SplitBC.size b n)

instance isAffine_groupScheme {K L : Type u} [Field K] [Field L] [Algebra K L]
    (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L) (d : ℕ) :
    IsAffine (groupScheme β σ d).X.left :=
  HermitianIsometry.isAffine_groupScheme _ _

/-- A discrete summand and a nonzero map into it, equivariant at the
specified place and with image fixed by the prescribed levels elsewhere. -/
def IsDiscreteGlobalization {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L) (b : SplitBC.Family) (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ signedGroup β σ b n)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (signedGroup β σ b n))).IsMulRightInvariant]
    (u : FinitePlace K) {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
    (heu' : Continuous eu.symm) (z : FinitePlacesAbove L u)
    (ez : E.Carrier ≃+* placeCompletion L (.inr z.val)) (B : Module.Basis (Fin 2) F.Carrier E.Carrier)
    (h : IsFieldAt β σ (.inr u) eu z ez B (QuasiSplitUnitary.conjugation F E))
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (signedGroup β σ b n) (.inr v)))
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (QuasiSplitUnitary.points F E b n) V)
    (P : Submodule ℂ (QuotientL2 K (signedGroup β σ b n) T i
      (positiveRationalQuotientHaarMeasure K (signedGroup β σ b n) T i)))
    (Tu : V →ₗ[ℂ] P) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (signedGroup β σ b n) T i
  let R := quotientL2RightAction K (signedGroup β σ b n) T i νQ
    (haarQuotientMeasureRightInvariant K (signedGroup β σ b n) T i hi I e hc)
  IsClosed (P : Set (QuotientL2 K (signedGroup β σ b n) T i νQ)) ∧ P ≠ ⊥ ∧
    (∀ (g : AdelicGroupPoints K (signedGroup β σ b n)), ∀ x ∈ P, R g x ∈ P) ∧
    (∀ Q : Submodule ℂ (QuotientL2 K (signedGroup β σ b n) T i νQ), Q ≤ P →
      IsClosed (Q : Set (QuotientL2 K (signedGroup β σ b n) T i νQ)) →
      (∀ (g : AdelicGroupPoints K (signedGroup β σ b n)), ∀ x ∈ Q, R g x ∈ Q) →
        Q = ⊥ ∨ Q = P) ∧
    Tu ≠ 0 ∧
    (∀ (g : QuasiSplitUnitary.points F E b n) (y : V),
      (Tu (π g y) : QuotientL2 K (signedGroup β σ b n) T i νQ) =
        R (ofPlace K (signedGroup β σ b n) (.inr u)
          (finitePointsHomeomorph u F E eu heu heu' h.presentation g)) (Tu y)) ∧
    ∀ (y : V) (v : FinitePlace K), v ≠ u → ∀ k ∈ Kf v,
      R (ofPlace K (signedGroup β σ b n) (.inr v) k) (Tu y) = Tu y

/-- The discrete representation and finite-level part of Mok's Lemma 3.3.2,
with the choice of fields and level from §7.2. -/
def UnitaryDiscreteGlobalizationStatement : Prop :=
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
        IsDiscreteGlobalization β σ b n T i hi I e hc u F E eu heu heu' z ez B h Kf π P Tu

end Langlands.Global.UnitaryMatrixModel
