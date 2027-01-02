import Langlands.Global.UnitaryDiscreteGlobalizationStatement
import Langlands.Global.SplitBCGenericParameter

/-!
# The unramified standard lift of a unitary discrete summand

Use the untwisted base change. A split place gives two lists of eigenvalues,
one inverse to the other. At an inert place the Frobenius over the quadratic
field gives inverse pairs in one list, with an extra `1` in odd dimension.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.UnitaryMatrixModel

attribute [local instance] SplitBC.padic_charZero
open _root_.Langlands.Global.AdelicFunctoriality

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The union, with multiplicities, of the spherical Satake parameters of
cuspidal summands over `L`, tested on their actual spaces at `w`. -/
def HasGLMultiset (D : ∀ m : ℕ, GeneralLinearCuspidalData L m) {r : ℕ} (N : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (N j)).space) (w : FinitePlace L) (S : Multiset ℂ) : Prop :=
  ∃ s : ∀ j, Fin (N j) → ℂˣ,
    (∀ j, HasSphericalEigencharacter
      (fun g x => (D (N j)).action (GeneralLinearCuspidalData.placeInclusion L (N j) w g) x)
      (FiniteAdelicGL.localIntegral L (N j) w).toSubgroup
      (GeneralLinear.upperTriangularSubgroup (N j) (w.adicCompletion L))
      (generalLinearSatakeCharacter w (s j)) (Pc j : Set (D (N j)).space)) ∧
    S = ∑ j, Finset.univ.val.map fun k => (s j k : ℂ)

/-- The untwisted lift at an inert place, evaluated on Frobenius upstairs. -/
def inertMultiset (b : SplitBC.Family) {n : ℕ} (t : Fin n → ℂˣ) : Multiset ℂ :=
  (if b = .oddSO then {1} else 0) +
    (Finset.univ.val.map fun i => (t i : ℂ)) + (Finset.univ.val.map fun i => ((t i)⁻¹ : ℂ))

/-- The inducing character including the square root of the Borel modulus.
Use the normalized valuation and residue cardinality over `L` on the first
`n` diagonal entries. Only the restriction to the Borel is used. -/
def inertSatakeCharacter (b : SplitBC.Family) {n : ℕ} {p : ℕ} [Fact p.Prime]
    (F E : PadicField.{u} p) [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (w : FinitePlace L) (eE : E.Carrier ≃+* placeCompletion L (.inr w))
    (t : Fin n → ℂˣ) (g : QuasiSplitUnitary.points F E b n) : ℂ :=
  ∏ i : Fin n, ((t i : ℂ) * ((placeResidueCard w ^
    (-(((SplitBC.size b n : ℝ) - 1 - 2 * (i : ℝ)) / 2)) : ℝ) : ℂ)) ^
      placeOrd w (eE (g.val.val (ClassicalMatrixModel.torusIndex b n i)
        (ClassicalMatrixModel.torusIndex b n i)))

variable [Algebra K L] (β : Module.Basis (Fin 2) K L) (σ : L ≃ₐ[K] L)
  (b : SplitBC.Family) (n : ℕ)

/-- Spherical matching in every presentation of an unramified place.
The first projection of a split group selects the first place of the ordered pair. -/
def MatchesAt (v : FinitePlace K) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : PlaceGroupPoints K (signedGroup β σ b n) (.inr v) → V → V) (A : Set V)
    (D : ∀ m : ℕ, GeneralLinearCuspidalData L m) {r : ℕ} (N : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (N j)).space) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    (eF : F.Carrier ≃+* placeCompletion K (.inr v)) (he : Continuous eF)
    (he' : Continuous eF.symm),
    (∀ (w w' : FinitePlacesAbove L v) (e : F.Carrier ≃+* placeCompletion L (.inr w.val))
      (e' : F.Carrier ≃+* placeCompletion L (.inr w'.val)),
      IsSplitAt σ (.inr v) eF w w' e e' →
      ∀ C : SplitComparison β σ (.inr v) eF (baseMap (.inr w.val) e),
        ∃ t : Fin (SplitBC.size b n) → ℂˣ,
          HasSphericalEigencharacter (fun g => act (C.points (SplitBC.size b n) g))
            (GeneralLinearGroup.integralSubgroup (SplitBC.Index b n)
              (ValuativeRel.valuation F.Carrier).integer)
            (GeneralLinear.upperTriangularSubgroup (SplitBC.size b n) F.Carrier)
            (fun g => generalLinearSatakeCharacter v t
              (Matrix.GeneralLinearGroup.map eF.toRingHom g)) A ∧
          HasGLMultiset D N Pc w.val (Finset.univ.val.map fun i => (t i : ℂ)) ∧
          HasGLMultiset D N Pc w'.val (Finset.univ.val.map fun i => ((t i)⁻¹ : ℂ))) ∧
    ∀ (E : PadicField.{u} p) [Algebra F.Carrier E.Carrier]
      [Algebra.IsQuadraticExtension F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
      (w : FinitePlacesAbove L v) (eE : E.Carrier ≃+* placeCompletion L (.inr w.val))
      (B : Module.Basis (Fin 2) F.Carrier E.Carrier)
      (h : IsFieldAt β σ (.inr v) eF w eE B (QuasiSplitUnitary.conjugation F E)),
      ∃ t : Fin n → ℂˣ,
        HasSphericalEigencharacter (fun g => act (finitePointsHomeomorph (b := b) (n := n)
          v F E eF he he' h.presentation g)) (QuasiSplitUnitary.integralModel F E b n)
          ((GeneralLinear.upperTriangularSubgroup (SplitBC.size b n) E.Carrier).comap
            (QuasiSplitUnitary.points F E b n).subtype)
          (inertSatakeCharacter b F E w.val eE t) A ∧
        HasGLMultiset D N Pc w.val (inertMultiset b t)

/-- The multiplicity-free cuspidal support of the generic standard lift of
`P` over `L`, as seen at all finite places away from `u`. -/
def IsGenericGlobalParameter
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ signedGroup β σ b n)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (signedGroup β σ b n))).IsMulRightInvariant]
    (u : FinitePlace K)
    (P : Submodule ℂ (QuotientL2 K (signedGroup β σ b n) T i
      (positiveRationalQuotientHaarMeasure K (signedGroup β σ b n) T i)))
    (D : ∀ m : ℕ, GeneralLinearCuspidalData L m) (r : ℕ) (N : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (N j)).space) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (signedGroup β σ b n) T i
  let R := quotientL2RightAction K (signedGroup β σ b n) T i νQ
    (haarQuotientMeasureRightInvariant K (signedGroup β σ b n) T i hi I e hc)
  (∀ j, 0 < N j) ∧
    (∀ j, (D (N j)).IsIrreducibleSummand (Pc j)) ∧
    Function.Injective (fun j => (⟨N j, Pc j⟩ : Σ m, Submodule ℂ (D m).space)) ∧
    ∑ j, N j = SplitBC.size b n ∧
    ∀ v : FinitePlace K, v ≠ u → MatchesAt β σ b n v
      (fun g x => R (ofPlace K (signedGroup β σ b n) (.inr v) g) x)
      (P : Set (QuotientL2 K (signedGroup β σ b n) T i νQ)) D N Pc

end Langlands.Global.UnitaryMatrixModel
