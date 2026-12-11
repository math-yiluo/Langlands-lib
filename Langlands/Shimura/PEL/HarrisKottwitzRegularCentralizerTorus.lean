import Langlands.Shimura.PEL.HarrisKottwitzRegularComplexCentralizerTorus
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSchemeModel
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerMeasures
import Langlands.Shimura.Unitary.InvolutionEtaleTorus
import Langlands.Shimura.Unitary.SimilitudeCentralizerTrace

/-! # The torus centralizer of a regular rational similitude -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open NumberField Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.AlgebraInvolution.SchemeModel
open Langlands.Shimura.KottwitzGlobal
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "Z" => rationalCentralizer D

/-- In the division case the centralizer of a regular rational similitude
is a torus, with a splitting over the rational algebraic closure. -/
def regularRationalCentralizerSplittingExtension (hD : D.IsDivision) (g₀ : (s).similitudes)
    (hreg : IsRegularRational D g₀) : TorusSplittingExtension (Z g₀).group where
  carrier := AlgebraicClosure ℚ
  field := inferInstance
  algebra := inferInstance
  isSplitTorus := by
    let B := (s).similitudeCentralizerAlgebra g₀
    let τ := (s).similitudeCentralizerInvolution g₀
    let : Module.Finite ℚ A := D.finite_rat
    let : DivisionRing A := D.divisionRingOfIsDivision hD
    let : Field B := { (s).similitudeCentralizerDivisionRing g₀ with
      mul_comm := regularCentralizer_mul_comm D hD hreg }
    let : Algebra.FormallyEtale ℚ B := Algebra.FormallyEtale.of_isSeparable ℚ B
    let : Algebra.FinitePresentation ℚ B :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    let : Algebra.Etale ℚ B := ⟨inferInstance, inferInstance⟩
    obtain ⟨z, hz⟩ : ∃ z : K, cmConjugation E K z ≠ z := by
      by_contra! h
      exact cmConjugation_ne_one E K (AlgEquiv.ext h)
    let t := z - cmConjugation E K z
    have ht : t ≠ 0 := sub_ne_zero.mpr hz.symm
    let v : B := ⟨algebraMap K A t, ((s).mem_similitudeCentralizerAlgebra_iff g₀ _).mpr
      (Algebra.commutes t _).symm⟩
    have hv : v ≠ 0 := by
      intro h
      apply ht ((algebraMap K A).injective ?_)
      rw [_root_.map_zero]
      exact congrArg (fun x : B => x.val) h
    let a : Bˣ := Units.mk0 v hv
    have ha : τ (a : B) = -(a : B) := by
      apply Subtype.ext
      change (s) (algebraMap K A t) = -algebraMap K A t
      rw [D.toSecondKindInvolution.rationalInvolution_center, ← _root_.map_neg]
      congr 1
      simp [t, cmConjugation_involutive E K z, neg_sub]
    let b := Module.finBasis ℚ B
    let L := AlgebraicClosure ℚ
    let : IsArtinianRing (L ⊗[ℚ] B) := isArtinian_of_tower L inferInstance
    let e := (GroupScheme.baseChange (Spec.algebraMap ℚ L)).mapIso
      (rationalCentralizerSchemeIso D g₀ b)
    exact ⟨_, inferInstance, ⟨e.trans (etaleSimilitudeSplitTorusIso τ b a ha)⟩⟩

theorem regularRationalCentralizer_isTorus (hD : D.IsDivision) (g₀ : (s).similitudes)
    (hreg : IsRegularRational D g₀) : IsTorus (Z g₀).group :=
  let e := regularRationalCentralizerSplittingExtension D hD g₀ hreg
  ⟨e.carrier, e.field, e.algebra, e.isSplitTorus⟩

/-- The rational classes in the ordinary adelic fiber of a regular
similitude have cardinality given by its relative Hasse kernel. -/
theorem card_regularRationalClassesAtRealAndFinite (hD : D.IsDivision)
    (g₀ : (s).similitudes) (hreg : IsRegularRational D g₀) :
    Nat.card (D.RationalClassesAtRealAndFinite ((s).diagonalPoints ℝ g₀)
      ((s).finiteAdelicDiagonal g₀)) = relativeHasseMultiplicity D g₀ :=
  card_rationalClassesAtRealAndFinite_of_connectedCentralizer D g₀
    (regularRationalCentralizer_isTorus D hD g₀ hreg).isRelativeTorus.geometricallyConnected

end Langlands.Shimura.PEL.KottwitzPointCount
