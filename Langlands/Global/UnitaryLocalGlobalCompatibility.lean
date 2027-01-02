import Langlands.Global.UnitaryGenericParameter
import Langlands.Representation.Smooth.Definitions
import Langlands.Endoscopy.GenericIntertwining.UnitaryTemperedInduction

/-!
# The unitary packet at the distinguished finite place

For degrees strictly below the bound, compare the standard restriction of
a parameter in the local packet system with the local components of the
generic standard lift of a discrete automorphic summand.
-/

noncomputable section

universe u uP uA v w i g r o a y

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Correspondence Langlands.Weil.Local
open Langlands.LocalFactor.CommonClosure
open Langlands.Endoscopy.QuasiSplitUnitary (unitaryIndex intermediateWeilOf IsTemperedOccurrence)
open Langlands.Global.AdelicFunctoriality

namespace Langlands.Global.UnitaryMatrixModel

attribute [local instance] QuasiSplitUnitary.intermediateAlgebra SplitBC.padic_charZero

/-- Identify the groups of the packet keys of one parity with the corresponding
p-adic matrix groups. -/
abbrev PacketPointIdentifications {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (b : SplitBC.Family) (q : Quadratic (localWeilGroup F))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) :=
  ∀ (m : ℕ) (ψ : (unitaryIndex q (SplitBC.size b m)).Param),
    ((L.table (unitaryIndex q (SplitBC.size b m)).extension).group
      ((unitaryIndex q (SplitBC.size b m)).key ψ)).X ≃ₜ* QuasiSplitUnitary.points F E b m

/-- Compatibility of a local packet system and GL correspondence with generic
standard lifts below `N`. Use the untwisted restriction to the Weil subgroup
cut out by the quadratic extension. -/
def IsLocalGlobalCompatible {p : ℕ} [Fact p.Prime] (F E : PadicField.{u} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    (E' : Extension F) (κ : E'.field ≃ₐ[Padic p] E.Carrier) (b : SplitBC.Family)
    (cGL : FullMap.{u,uP,uA} E) (q : Quadratic (localWeilGroup F))
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (eL : PacketPointIdentifications F E b q L) (N : ℕ) : Prop :=
  (∀ x : F.Carrier, κ (algebraMap F.Carrier E'.field x) = algebraMap F.Carrier E.Carrier x) →
  q.val.ker = weilSubgroup F E' →
  ∀ m : ℕ, SplitBC.size b m < N →
  ∀ (V : Type y) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (QuasiSplitUnitary.points F E b m) V)
    [MeasurableSpace (QuasiSplitUnitary.points F E b m ⧸
      Subgroup.center (QuasiSplitUnitary.points F E b m))]
    [BorelSpace (QuasiSplitUnitary.points F E b m ⧸
      Subgroup.center (QuasiSplitUnitary.points F E b m))]
    (ν : Measure (QuasiSplitUnitary.points F E b m ⧸
      Subgroup.center (QuasiSplitUnitary.points F E b m))) [ν.IsHaarMeasure],
    π.IsIrreducible → IsSquareIntegrableModCenter π ν →
  ∀ (K H : Type u) [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra K H] [NumberField.IsTotallyReal K] [NumberField.IsTotallyComplex H]
    (β : Module.Basis (Fin 2) K H) (σ : H ≃ₐ[K] H), σ ≠ 1 →
  ∀ (u : FinitePlace K) (eu : F.Carrier ≃+* placeCompletion K (.inr u))
    (heu : Continuous eu) (heu' : Continuous eu.symm) (z : FinitePlacesAbove H u)
    (ez : E.Carrier ≃+* placeCompletion H (.inr z.val)) (B : Module.Basis (Fin 2) F.Carrier E.Carrier)
    (h : IsFieldAt β σ (.inr u) eu z ez B (QuasiSplitUnitary.conjugation F E))
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (signedGroup β σ b m) (.inr v))),
    (∀ v : FinitePlace K, v ≠ u → IsStandardHyperspecial β σ b m v (Kf v)) →
    {v : FinitePlace K | Kf v ≠ integralSubgroup β σ (SplitBC.size b m) v}.Finite →
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ signedGroup β σ b m)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (signedGroup β σ b m))).IsMulRightInvariant]
    (P : Submodule ℂ (QuotientL2 K (signedGroup β σ b m) T i
      (positiveRationalQuotientHaarMeasure K (signedGroup β σ b m) T i)))
    (Tu : V →ₗ[ℂ] P),
    IsDiscreteGlobalization β σ b m T i hi I e hc u F E eu heu heu' z ez B h Kf π P Tu →
  ∀ (D : ∀ n : ℕ, GeneralLinearCuspidalData H n) (r : ℕ) (Nj : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (Nj j)).space),
    IsGenericGlobalParameter β σ b m T i hi I e hc u P D r Nj Pc →
  ∀ (W : Fin r → Type y) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (τ : ∀ j, Representation ℂ (GeneralLinear (Nj j) E.Carrier) (W j))
    (Tj : ∀ j, W j →ₗ[ℂ] Pc j),
    (∀ j, (τ j).IsIrreducible ∧ Langlands.IsAdmissible (τ j) ∧ Tj j ≠ 0 ∧
      ∀ (g : GeneralLinear (Nj j) E.Carrier) (x : W j),
        (Tj j (τ j g x) : (D (Nj j)).space) =
          (D (Nj j)).action (GeneralLinearCuspidalData.placeInclusion H (Nj j) z.val
            (Matrix.GeneralLinearGroup.map ez.toRingHom g)) (Tj j x)) →
  ∃ (ψ : (unitaryIndex q (SplitBC.size b m)).Param)
    (φ₀ : LRep .nonarchimedean (weilSubgroup F E') (SplitBC.size b m)),
    IsTemperedOccurrence F E E' b m q L ψ (eL m ψ) φ₀ π ∧
    ∃ ρ : ∀ j, LRep .nonarchimedean (weilSubgroup F E') (Nj j),
      (∀ j (hj : 0 < Nj j), IsGLParameterOf E cGL ⟨Nj j, hj⟩
        (intermediateWeilOf F E E' κ).toMulEquiv.toMonoidHom (ρ j) (τ j)) ∧
      ∃ (eσ : (Σ j, Fin (Nj j)) ≃ Fin (SplitBC.size b m)) (A : ComplexGL (SplitBC.size b m)),
        ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL _) : Matrix _ _ ℂ) =
          Matrix.reindex eσ eσ (Matrix.blockDiagonal' fun j => ((ρ j).val t : Matrix _ _ ℂ))

end Langlands.Global.UnitaryMatrixModel
