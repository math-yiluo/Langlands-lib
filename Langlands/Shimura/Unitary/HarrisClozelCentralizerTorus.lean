import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.RelativeCommutativity
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.Shimura.Unitary.SimilitudeCentralizerTrace
import Langlands.Shimura.Unitary.InvolutionEtaleUnitaryTorus
import Langlands.Shimura.Unitary.InvolutionUnitaryTestPoints
import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Langlands.GroupScheme Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

namespace Langlands.Shimura.HarrisClozel
open AlgebraInvolution AlgebraInvolution.SchemeModel KottwitzLocal UnitaryFundamentalLemma

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  (g₀ : D.rationalInvolution.similitudes) {d : ℕ}
  (b : Module.Basis (Fin d) ℚ (D.rationalInvolution.similitudeCentralizerAlgebra g₀))

local notation "s" => D.rationalInvolution
local notation "τ" => (s).similitudeCentralizerInvolution g₀
local notation "Z" => unitaryGroupScheme b τ

omit [IsScalarTower ℚ K A] in
/-- The multiplier-one part of the centralizer of a rational similitude with commutative centralizer algebra in a
unitary division datum is a torus. -/
theorem unitaryCentralizer_isTorus (hD : D.IsDivision) (hreg : ∀ x y : (s).similitudeCentralizerAlgebra g₀, x * y = y * x) :
    IsTorus Z := by
  let B := (s).similitudeCentralizerAlgebra g₀
  let : Module.Finite ℚ A := D.finite_rat
  let : DivisionRing A := D.divisionRingOfIsDivision hD
  let : Field B := { (s).similitudeCentralizerDivisionRing g₀ with
    mul_comm := hreg }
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
  let L := AlgebraicClosure ℚ
  let : IsArtinianRing (L ⊗[ℚ] B) := isArtinian_of_tower L inferInstance
  exact ⟨L, inferInstance, inferInstance, _, inferInstance, ⟨etaleUnitarySplitTorusIso τ b a ha⟩⟩

variable {p : ℕ} [Fact p.Prime]
local notation "Fp" => BaseField p
local notation "Test" => CommAlgCat (CommRingCat.of Fp)

/-- Scalar extension of the rational unitary centralizer to the local field. -/
def chartCentralizerGroup (p : ℕ) [Fact p.Prime] : GroupScheme (Spec (CommRingCat.of (BaseField p))) :=
  (GroupScheme.baseChange (Spec.algebraMap ℚ (CommAlgCat.of ℚ (BaseField p)))).obj Z

omit [IsScalarTower ℚ K A] in
theorem chartCentralizerGroup_isTorus (hD : D.IsDivision) (hreg : ∀ x y : (s).similitudeCentralizerAlgebra g₀, x * y = y * x) :
    IsTorus (chartCentralizerGroup D g₀ b p) :=
  (unitaryCentralizer_isTorus D g₀ b hD hreg).baseChange (K := Fp)

theorem testUnit_extendUnit (R : Test) (a : Aˣ) :
    testUnit R (extendUnit Fp a) = extendUnit (Fp ⊗[Fp] R) a := by
  let f := (Algebra.TensorProduct.includeLeft : Fp →ₐ[Fp] Fp ⊗[Fp] R).restrictScalars ℚ
  apply Units.ext
  change changeCoefficients f ((1 : Fp) ⊗ₜ[ℚ] a.val) = (1 : Fp ⊗[Fp] R) ⊗ₜ[ℚ] a.val
  rw [changeCoefficients_tmul, _root_.map_one]

variable {gamma : UnitaryPoints p D}
  (hg : unitaryUnit p D gamma = extendUnit (BaseField p) (D.rationalInvolution.underlyingUnit g₀))

include hg in
/-- The chart test centralizer is the diagonal unitary centralizer. -/
theorem unitaryCentralizerOn_eq_diagonal (R : Test) :
    unitaryCentralizerOn D gamma R = (s).diagonalUnitaryCentralizer g₀ (Fp ⊗[Fp] R) := by
  unfold unitaryCentralizerOn
  rw [hg, testUnit_extendUnit]

include hg in
/-- The diagonal unit still has commutative commutant on every test algebra. -/
theorem commute_of_testUnit_diagonal (hc : ∀ x y : (s).similitudeCentralizerAlgebra g₀,
    x * y = y * x) (R : Test) {x y : (Fp ⊗[Fp] R) ⊗[ℚ] A}
    (hx : Commute (testUnit R (unitaryUnit p D gamma)).val x)
    (hy : Commute (testUnit R (unitaryUnit p D gamma)).val y) : Commute x y := by
  rw [hg, testUnit_extendUnit] at hx hy
  exact (s).commute_of_diagonal_centralizer g₀ hc hx hy

end Langlands.Shimura.HarrisClozel
