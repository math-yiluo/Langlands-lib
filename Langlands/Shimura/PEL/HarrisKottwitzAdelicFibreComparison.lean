import Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses
import Langlands.Shimura.PEL.HarrisKottwitzRationalClassChange
import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicLift
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCount
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

/-! # The real and finite adelic conjugacy fiber as a scheme conjugacy fiber -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open NumberField Langlands.Global Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj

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
local notation "G" => D.rationalGroupScheme
local notation "Gℚ" => (s).similitudes
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal
local notation "sectionAt" => rationalSchemePoint D

private theorem affinePointMap_rationalSchemePoint (R : Type) [CommRing R] [Algebra ℚ R]
    (g₀ : Gℚ) :
    (G).affinePointMap (CommAlgCat.ofHom (Algebra.ofId ℚ R)) (D.rationalPointsEquiv.symm g₀) =
      toUnit (ringTest ℚ R) ≫ sectionAt g₀ := by
  have h : (ringTestSelfIso ℚ).hom ≫ sectionAt g₀ = D.rationalPointsEquiv.symm g₀ :=
    (rationalCoeffEquiv ℚ G).apply_symm_apply _
  rw [GroupScheme.affinePointMap_apply, ← h]
  let a : ringTest ℚ R ⟶ ringTest ℚ ℚ :=
    (algSpec (CommRingCat.of ℚ)).map (CommAlgCat.ofHom (Algebra.ofId ℚ R)).op
  change a ≫ (ringTestSelfIso ℚ).hom ≫ sectionAt g₀ = _
  rw [← Category.assoc]
  exact congrArg (· ≫ sectionAt g₀) (toUnit_unique _ _)

private theorem extend_rationalSchemePoint (R : Type) [CommRing R] [Algebra ℚ R] (g₀ : Gℚ) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ R) (toUnit (ringTest ℚ R) ≫ sectionAt g₀) =
      (s).diagonalPoints R g₀ := by
  refine (congrArg (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ R))
    (affinePointMap_rationalSchemePoint D R g₀).symm).trans ?_
  exact (D.affinePointsEquiv_affinePointMap_rational _ _).trans
    (congrArg ((s).diagonalPoints R) (D.rationalPointsEquiv.apply_symm_apply g₀))

private theorem isConjOnCover_of_geometricallyConjugate {g₀ g₁ : Gℚ}
    (h : (s).IsGeometricallyConjugate g₀ g₁) :
    IsConjOnCover (Over.mk (algebraBaseMap ℚ (AlgebraicClosure ℚ))) (sectionAt g₀) (sectionAt g₁) := by
  let R := AlgebraicClosure ℚ
  let e : (ringTest ℚ R ⟶ (G).X) ≃* (s).Points R :=
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ R)
  have hg₀ := extend_rationalSchemePoint D R g₀
  have hg₁ := extend_rationalSchemePoint D R g₁
  change IsConj ((s).diagonalPoints R g₀) ((s).diagonalPoints R g₁) at h
  rw [← hg₀, ← hg₁] at h
  have h' := e.symm.toMonoidHom.map_isConj h
  change IsConj (e.symm (e (toUnit (ringTest ℚ R) ≫ sectionAt g₀)))
    (e.symm (e (toUnit (ringTest ℚ R) ≫ sectionAt g₁))) at h'
  rw [e.symm_apply_apply, e.symm_apply_apply] at h'
  obtain ⟨g, hg⟩ := isConj_iff.mp h'
  refine ⟨g⁻¹, ?_⟩
  change toUnit (ringTest ℚ R) ≫ sectionAt g₁ =
    g⁻¹⁻¹ * (toUnit (ringTest ℚ R) ≫ sectionAt g₀) * g⁻¹
  rw [inv_inv]
  exact hg.symm

private theorem adelicPointsContinuousEquiv_extend (g₀ : Gℚ) :
    D.adelicPointsContinuousEquiv
      (toUnit (ringTest ℚ (Adeles ℚ)) ≫ sectionAt g₀) = D.rationalDiagonal g₀ := by
  have h := affinePointMap_rationalSchemePoint D (Adeles ℚ) g₀
  change AdelicGroupPoints.rational ℚ G (D.rationalPointsEquiv.symm g₀) = _ at h
  exact (congrArg D.adelicPointsContinuousEquiv h.symm).trans
    ((D.adelicPointsContinuousEquiv_rational _).trans
      (congrArg D.rationalDiagonal (D.rationalPointsEquiv.apply_symm_apply g₀)))

omit [IsScalarTower ℚ K A] in
private theorem isConj_rationalDiagonal_iff {g₀ g₁ : Gℚ} :
    IsConj (D.rationalDiagonal g₀) (D.rationalDiagonal g₁) ↔
      IsConj (atReal g₀) (atReal g₁) ∧ IsConj (atFinite g₀) (atFinite g₁) := by
  constructor
  · intro h
    exact ⟨(MonoidHom.fst _ _).map_isConj h, (MonoidHom.snd _ _).map_isConj h⟩
  · rintro ⟨hr, hf⟩
    obtain ⟨r, hr⟩ := isConj_iff.mp hr
    obtain ⟨f, hf⟩ := isConj_iff.mp hf
    exact isConj_iff.mpr ⟨(r, f), Prod.ext hr hf⟩

/-- Conjugacy of rational sections over the adele ring is ordinary conjugacy
on both the real and finite adelic factors. -/
theorem isConjAdelic_rationalSchemePoint_iff {g₀ g₁ : Gℚ} :
    IsConjAdelic (sectionAt g₀) (sectionAt g₁) ↔
      IsConj (atReal g₀) (atReal g₁) ∧ IsConj (atFinite g₀) (atFinite g₁) := by
  let e := D.adelicPointsContinuousEquiv.toMulEquiv
  let x : AdelicGroupPoints ℚ G := toUnit (ringTest ℚ (Adeles ℚ)) ≫ sectionAt g₀
  let y : AdelicGroupPoints ℚ G := toUnit (ringTest ℚ (Adeles ℚ)) ≫ sectionAt g₁
  have hx : e x = D.rationalDiagonal g₀ := adelicPointsContinuousEquiv_extend D g₀
  have hy : e y = D.rationalDiagonal g₁ := adelicPointsContinuousEquiv_extend D g₁
  change IsConj x y ↔ _
  rw [← isConj_rationalDiagonal_iff D, ← hx, ← hy]
  refine ⟨e.toMonoidHom.map_isConj, fun h => ?_⟩
  have h' := e.symm.toMonoidHom.map_isConj h
  simpa only [MulEquiv.coe_toMonoidHom, e.symm_apply_apply] using h'

/-- Ordinary conjugacy in the real and finite adelic groups gives the same
rational conjugacy fiber as conjugacy in the scheme's adelic points. -/
def rationalClassesAtRealAndFiniteEquivAdelicallyConjugateClasses (g₀ : Gℚ) :
    D.RationalClassesAtRealAndFinite (atReal g₀) (atFinite g₀) ≃
      AdelicallyConjugateClasses (F := ℚ) (sectionAt g₀) := by
  let e := D.rationalPointsEquiv.symm.trans (rationalCoeffEquiv ℚ G).symm
  refine Quotient.congr (Equiv.subtypeEquiv e.toEquiv fun g₁ => ?_) ?_
  · change (IsConj (atReal g₁) (atReal g₀) ∧ IsConj (atFinite g₁) (atFinite g₀)) ↔
      IsConjOnCover (Over.mk (algebraBaseMap ℚ (AlgebraicClosure ℚ))) (sectionAt g₀) (sectionAt g₁) ∧
        IsConjAdelic (sectionAt g₀) (sectionAt g₁)
    rw [isConjAdelic_rationalSchemePoint_iff]
    constructor
    · rintro ⟨hr, hf⟩
      exact ⟨isConjOnCover_of_geometricallyConjugate D
        (D.isGeometricallyConjugate_of_isConj_diagonalPoints ℝ hr.symm), hr.symm, hf.symm⟩
    · rintro ⟨_, hr, hf⟩
      exact ⟨hr.symm, hf.symm⟩
  · intro a b
    change IsConj a.val b.val ↔ IsConj (e a.val) (e b.val)
    refine ⟨e.toMonoidHom.map_isConj, fun h => ?_⟩
    have h' := e.symm.toMonoidHom.map_isConj h
    simpa only [MulEquiv.coe_toMonoidHom, e.symm_apply_apply] using h'

private theorem rationalGroupScheme_isAffineHom : IsAffineHom (G).X.hom := by
  change IsAffineHom (Spec.map (CommRingCat.ofHom
    (algebraMap ℚ ((s).similitudeCoordinateRing D.rationalBasis))))
  infer_instance

/-- The rational centralizer is affine and locally of finite type as a closed
subgroup of the rational similitude group. In characteristic zero it is smooth. -/
theorem rationalCentralizer_smooth (g₀ : Gℚ) : Smooth (rationalCentralizer D g₀).group.X.hom := by
  let Z := rationalCentralizer D g₀
  let : IsAffineHom (G).X.hom := rationalGroupScheme_isAffineHom D
  exact affineCartierSmooth ℚ Z.group Z.closed.isAffineHom Z.closed.locallyOfFiniteType

/-- For a geometrically connected rational centralizer, the conjugacy fiber
over the two adelic factors has the relative Hasse cardinality. -/
theorem card_rationalClassesAtRealAndFinite_of_connectedCentralizer (g₀ : Gℚ)
    (h : GeometricallyConnected (rationalCentralizer D g₀).group.X.hom) :
    Nat.card (D.RationalClassesAtRealAndFinite (atReal g₀) (atFinite g₀)) =
      relativeHasseMultiplicity D g₀ := by
  let Z := rationalCentralizer D g₀
  let : Smooth Z.group.X.hom := rationalCentralizer_smooth D g₀
  let : GeometricallyConnected Z.group.X.hom := h
  let : IsAffineHom (G).X.hom := rationalGroupScheme_isAffineHom D
  exact Nat.card_congr ((rationalClassesAtRealAndFiniteEquivAdelicallyConjugateClasses D g₀).trans
    (adelicallyConjugateClassesEquivRelativeHasseKernel Z.represents))

end Langlands.Shimura.PEL.KottwitzPointCount
