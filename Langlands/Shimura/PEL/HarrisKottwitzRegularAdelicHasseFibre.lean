import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses
import Langlands.Shimura.PEL.HarrisKottwitzGeometricConjugateTransporter
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerTorus
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints

/-! # The relative Hasse kernel counts a regular adelic fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.SemiCartesianMonoidalCategory NumberField Opposite
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Shimura.PEL.KottwitzPointCount
open scoped CategoryTheory.MonObj

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Gq" => (σ).similitudes
local notation "Gℝ" => (σ).Points ℝ
local notation "Gf" => (σ).FiniteAdelicPoints

/-- Rational conjugacy classes in a specified rational stable class and
ordinary real and finite adelic classes. -/
def RegularAdelicRationalClasses (gamma : Gq) (x : Gℝ) (y : Gf) : Type :=
  Quotient ((IsConj.setoid Gq).comap
    (Subtype.val : {z : Gq // (σ).IsGeometricallyConjugate gamma z ∧
      IsConj ((σ).diagonalPoints ℝ z) x ∧ IsConj ((σ).finiteAdelicDiagonal z) y} → Gq))

private def schemePointEquiv : Gq ≃* rationalPoints G :=
  ((rationalCoeffEquiv ℚ G).trans D.rationalPointsEquiv).symm

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem schemePointEquiv_apply (gamma : Gq) :
    schemePointEquiv D gamma = rationalSchemePoint D gamma := rfl

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem coeff_pullback (R : Type) [CommRing R] [Algebra ℚ R]
    (x : rationalPoints G) :
    (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId ℚ R)) (rationalCoeffEquiv ℚ G x) =
      toUnit (ringTest ℚ R) ≫ x := by
  rw [GroupScheme.affinePointMap_apply]
  change _ ≫ (ringTestSelfIso ℚ).hom ≫ x = _
  rw [← Category.assoc]
  congr 1

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem affinePoint_pullback (R : Type) [CommRing R] [Algebra ℚ R] (gamma : Gq) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ R) (toUnit (ringTest ℚ R) ≫ schemePointEquiv D gamma) =
      (σ).diagonalPoints R gamma := by
  rw [← coeff_pullback]
  exact (D.affinePointsEquiv_affinePointMap_rational
    (CommAlgCat.ofHom (Algebra.ofId ℚ R)) (rationalCoeffEquiv ℚ G (schemePointEquiv D gamma))).trans
      (congrArg ((σ).diagonalPoints R)
        ((schemePointEquiv D).symm_apply_apply gamma))

private theorem isConj_equiv_iff {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {x y : X} :
    IsConj (e x) (e y) ↔ IsConj x y := by
  refine ⟨fun h => ?_, e.toMonoidHom.map_isConj⟩
  have h' := e.symm.toMonoidHom.map_isConj h
  change IsConj (e.symm (e x)) (e.symm (e y)) at h'
  simpa only [e.symm_apply_apply] using h'

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem isConjOnCover_iff (gamma z : Gq) :
    IsConjOnCover (Over.mk (algebraBaseMap ℚ (AlgebraicClosure ℚ)))
      (schemePointEquiv D gamma) (schemePointEquiv D z) ↔
      (σ).IsGeometricallyConjugate gamma z := by
  let x := toUnit (ringTest ℚ (AlgebraicClosure ℚ)) ≫ schemePointEquiv D gamma
  let y := toUnit (ringTest ℚ (AlgebraicClosure ℚ)) ≫ schemePointEquiv D z
  have h : IsConjOnCover (Over.mk (algebraBaseMap ℚ (AlgebraicClosure ℚ)))
      (schemePointEquiv D gamma) (schemePointEquiv D z) ↔ IsConj x y := by
    change (∃ g, y = g⁻¹ * x * g) ↔ IsConj x y
    constructor
    · rintro ⟨g, hg⟩
      exact isConj_iff.mpr ⟨g⁻¹, by simpa only [inv_inv] using hg.symm⟩
    · intro hc
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      exact ⟨g⁻¹, by simpa only [inv_inv] using hg.symm⟩
  rw [h]
  unfold AlgebraInvolution.IsGeometricallyConjugate
  rw [← affinePoint_pullback D (AlgebraicClosure ℚ) gamma, ← affinePoint_pullback D (AlgebraicClosure ℚ) z]
  exact (isConj_equiv_iff (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (AlgebraicClosure ℚ)))).symm

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem adelicPoint_pullback (gamma : Gq) :
    D.adelicPointsContinuousEquiv (toUnit (ringTest ℚ (Adeles ℚ)) ≫ schemePointEquiv D gamma) =
      D.rationalDiagonal gamma := by
  rw [← coeff_pullback]
  exact (D.adelicPointsContinuousEquiv_rational (rationalCoeffEquiv ℚ G (schemePointEquiv D gamma))).trans
    (congrArg D.rationalDiagonal ((schemePointEquiv D).symm_apply_apply gamma))

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
private theorem isConjAdelic_iff (gamma z : Gq) :
    IsConjAdelic (schemePointEquiv D gamma) (schemePointEquiv D z) ↔
      IsConj ((σ).diagonalPoints ℝ z) ((σ).diagonalPoints ℝ gamma) ∧
      IsConj ((σ).finiteAdelicDiagonal z) ((σ).finiteAdelicDiagonal gamma) := by
  let pullback (w : Gq) : AdelicGroupPoints ℚ G :=
    toUnit (ringTest ℚ (Adeles ℚ)) ≫ schemePointEquiv D w
  let e := D.adelicPointsContinuousEquiv.toMulEquiv
  change IsConj (pullback gamma) (pullback z) ↔ _
  have hg : e (pullback gamma) = D.rationalDiagonal gamma := adelicPoint_pullback D gamma
  have hz : e (pullback z) = D.rationalDiagonal z := adelicPoint_pullback D z
  rw [← isConj_equiv_iff e, hg, hz]
  constructor
  · intro h
    exact ⟨(MonoidHom.fst _ _).map_isConj h.symm, (MonoidHom.snd _ _).map_isConj h.symm⟩
  · rintro ⟨h, hf⟩
    obtain ⟨a, ha⟩ := isConj_iff.mp h.symm
    obtain ⟨b, hb⟩ := isConj_iff.mp hf.symm
    exact isConj_iff.mpr ⟨(a, b), Prod.ext ha hb⟩

/-- The rational classes in the adelic fibre of a regular rational
similitude are in bijection with its relative Hasse kernel. -/
def regularAdelicRationalClassesEquiv (gamma : Gq) (hgamma : IsRegularRational D gamma) :
    RegularAdelicRationalClasses D gamma ((σ).diagonalPoints ℝ gamma)
      ((σ).finiteAdelicDiagonal gamma) ≃
      NumberFieldHasseKernel.Relative
        (Langlands.Shimura.PEL.KottwitzPointCount.rationalCentralizer D gamma).hom := by
  let e := schemePointEquiv D
  let T := Langlands.Shimura.PEL.KottwitzPointCount.rationalCentralizer D gamma
  have hT : RelativeTorus.IsTorus T.group :=
    IsTorus.isRelativeTorus (regularRationalCentralizerTorus D C gamma hgamma)
  let : Smooth T.group.X.hom := hT.smooth
  let : GeometricallyConnected T.group.X.hom := hT.geometricallyConnected
  have h : RegularAdelicRationalClasses D gamma ((σ).diagonalPoints ℝ gamma)
      ((σ).finiteAdelicDiagonal gamma) ≃ AdelicallyConjugateClasses (e gamma) := by
    apply Quotient.congr (e.toEquiv.subtypeEquiv fun z =>
      and_congr (isConjOnCover_iff D gamma z).symm (isConjAdelic_iff D gamma z).symm)
    intro x y
    exact (isConj_equiv_iff e).symm
  rw [schemePointEquiv_apply] at h
  exact h.trans (adelicallyConjugateClassesEquivRelativeHasseKernel T.represents)

/-- The regular adelic fibre of a rational point has cardinality given by
its relative Hasse multiplicity. -/
def RegularAdelicHasseMultiplicityStatement {E K A : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : Prop :=
  ∀ (gamma : D.rationalInvolution.similitudes), IsRegularRational D gamma →
    Nat.card (RegularAdelicRationalClasses D gamma (D.rationalInvolution.diagonalPoints ℝ gamma)
      (D.rationalInvolution.finiteAdelicDiagonal gamma)) = relativeHasseMultiplicity D gamma

theorem regularAdelicHasseMultiplicity : RegularAdelicHasseMultiplicityStatement D C := by
  intro gamma hgamma
  exact Nat.card_congr (regularAdelicRationalClassesEquiv D C gamma hgamma)

end Langlands.Shimura.KottwitzGlobal
