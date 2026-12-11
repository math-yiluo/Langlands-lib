import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicLift
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres

/-! # Indexing regular geometric terms by adelic class -/

noncomputable section

open NumberField
open Langlands.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "s" => D.rationalInvolution
local notation "Gℚ" => (s).similitudes
local notation "atReal" => (s).diagonalPoints ℝ
local notation "atFinite" => (s).finiteAdelicDiagonal
local notation "Index" => Σ a : RegularRationalStableClass D, RegularAdelicClass D a

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal real and finite points of a rational point stably conjugate
to the representative define an ordinary adelic class. -/
def RegularAdelicClass.ofRational (a : RegularRationalStableClass D) (γ : Gℚ)
    (h : (s).IsGeometricallyConjugate a.representative.val γ) : RegularAdelicClass D a :=
  Quotient.mk _ ⟨(atReal γ, atFinite γ), by
    constructor
    · unfold KottwitzReal.IsStablyConjugate
      simpa only [AlgebraInvolution.pointsMap_diagonalPoints] using h.overField (L := ℂ)
    · intro v
      rw [AlgebraInvolution.finiteLocalMap_diagonal, AlgebraInvolution.pointsMap_diagonalPoints]
      exact @IsGeometricallyConjugate.overField A (AlgebraicClosure (FiniteCompletion ℚ v))
        _ _ _ (@AlgebraicClosure.instAlgebra (FiniteCompletion ℚ v) _ ℚ _
          (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)) _ _ _ _ h⟩

theorem RegularAdelicClass.ofRational_eq_iff {a : RegularRationalStableClass D}
    {γ η : Gℚ} {hγ : (s).IsGeometricallyConjugate a.representative.val γ}
    {hη : (s).IsGeometricallyConjugate a.representative.val η} :
    RegularAdelicClass.ofRational D a γ hγ = RegularAdelicClass.ofRational D a η hη ↔
      IsConj (atReal γ) (atReal η) ∧ IsConj (atFinite γ) (atFinite η) :=
  ⟨Quotient.exact, fun hc => Quotient.sound hc⟩

theorem RegularAdelicClass.ofRational_lift {a : RegularRationalStableClass D}
    {b : RegularAdelicClass D a} (r : RegularAdelicLift D a b) :
    RegularAdelicClass.ofRational D a r.val r.property.1 = b :=
  (Quotient.sound r.property.2).trans (Quotient.out_eq b)

/-- Assign to a regular rational point its rational stable class and its
ordinary adelic class within that stable class. -/
def regularGeometricIndex (γ : Gℚ) (hγ : IsRegularRational D γ) : Index :=
  let a := regularRationalClass γ hγ
  ⟨a, RegularAdelicClass.ofRational D a γ (Quotient.exact (Quotient.out_eq a))⟩

theorem regularGeometricIndex_eq_of_geometricConj (γ : Gℚ) (hγ : IsRegularRational D γ)
    {a : RegularRationalStableClass D} (h : (s).IsGeometricallyConjugate a.representative.val γ) :
    regularGeometricIndex D γ hγ = ⟨a, RegularAdelicClass.ofRational D a γ h⟩ := by
  have ha : a = regularRationalClass γ hγ := (Quotient.out_eq a).symm.trans (Quotient.sound h)
  subst a
  rfl

variable [IsScalarTower ℚ K A]

/-- The fiber over a chosen lift consists of the regular rational points
ordinarily conjugate to it on both adelic factors. -/
theorem regularGeometricIndex_eq_iff (γ : Gℚ) (hγ : IsRegularRational D γ)
    (i : Index) (r : RegularAdelicLift D i.1 i.2) :
    regularGeometricIndex D γ hγ = i ↔
      IsConj (atReal γ) (atReal r.val) ∧ IsConj (atFinite γ) (atFinite r.val) := by
  rcases i with ⟨a, b⟩
  have hr := RegularAdelicClass.ofRational_lift D r
  constructor
  · intro h
    have ha : a = regularRationalClass γ hγ := (congrArg Sigma.fst h).symm
    have hgeo : (s).IsGeometricallyConjugate a.representative.val γ :=
      Quotient.exact ((Quotient.out_eq a).trans ha)
    rw [regularGeometricIndex_eq_of_geometricConj D γ hγ hgeo] at h
    have hb : RegularAdelicClass.ofRational D a γ hgeo = b := by simpa using h
    exact (RegularAdelicClass.ofRational_eq_iff D).mp (hb.trans hr.symm)
  · intro h
    have hgeo : (s).IsGeometricallyConjugate a.representative.val γ :=
      r.property.1.trans (D.isGeometricallyConjugate_of_isConj_diagonalPoints ℝ h.1).symm
    rw [regularGeometricIndex_eq_of_geometricConj D γ hγ hgeo]
    exact congrArg (Sigma.mk a) (((RegularAdelicClass.ofRational_eq_iff D).mpr h).trans hr)

end Langlands.Shimura.KottwitzGlobal
