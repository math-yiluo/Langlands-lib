import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricIndex
import Langlands.Shimura.PEL.HarrisKottwitzRegularAdelicHasseFibre
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres

/-! # The stable and adelic class of a regular rational point -/

noncomputable section

open NumberField
open Langlands.Global Langlands.Shimura.AlgebraInvolution
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzGlobal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "γr" γ:max => (σ).diagonalPoints ℝ γ
local notation "γf" γ:max => (σ).finiteAdelicDiagonal γ

/-- Diagonal images of geometrically conjugate rational points are stably
conjugate at the real place and every finite place. -/
theorem hasStableLocalComponents_diagonal {γ η : Gℚ}
    (h : (σ).IsGeometricallyConjugate γ η) :
    HasStableLocalComponents D γ (γr η) (γf η) := by
  constructor
  · unfold KottwitzReal.IsStablyConjugate
    simpa only [pointsMap_diagonalPoints] using h.overField (L := ℂ)
  · intro v
    rw [finiteLocalMap_diagonal, pointsMap_diagonalPoints]
    exact @IsGeometricallyConjugate.overField A (AlgebraicClosure (FiniteCompletion ℚ v))
      _ _ _ (@AlgebraicClosure.instAlgebra (FiniteCompletion ℚ v) _ ℚ _
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)) _ _ _ _ h

/-- The ordinary adelic class of a rational point in the specified stable
class. -/
def regularAdelicClassOf (a : RegularRationalStableClass D) (γ : Gℚ)
    (h : (σ).IsGeometricallyConjugate a.representative.val γ) :
    RegularAdelicClass D a :=
  RegularAdelicClass.ofRational D a γ h

/-- The adelic class agrees with a given class exactly when both ordinary
local classes agree. -/
theorem regularAdelicClassOf_eq_iff (a : RegularRationalStableClass D)
    (b : RegularAdelicClass D a) (γ : Gℚ)
    (h : (σ).IsGeometricallyConjugate a.representative.val γ) :
    regularAdelicClassOf D a γ h = b ↔
      IsConj (γr γ) (Quotient.out b).val.1 ∧
      IsConj (γf γ) (Quotient.out b).val.2 := by
  constructor
  · intro hb
    exact Quotient.exact (hb.trans (Quotient.out_eq b).symm)
  · intro hb
    exact (Quotient.sound hb).trans (Quotient.out_eq b)

/-- The joint stable and ordinary adelic index of a regular rational point. -/
def regularRationalAdelicIndex (γ : Gℚ) (hγ : IsRegularRational D γ) :
    Σ a : RegularRationalStableClass D, RegularAdelicClass D a :=
  regularGeometricIndex D γ hγ

/-- Equality to an index expresses membership in its stable and ordinary
adelic classes. -/
theorem regularRationalAdelicIndex_eq_iff (γ : Gℚ) (hγ : IsRegularRational D γ)
    (a : RegularRationalStableClass D) (b : RegularAdelicClass D a) :
    regularRationalAdelicIndex D γ hγ = ⟨a, b⟩ ↔
      (σ).IsGeometricallyConjugate a.representative.val γ ∧
      IsConj (γr γ) (Quotient.out b).val.1 ∧
      IsConj (γf γ) (Quotient.out b).val.2 := by
  let aγ := regularRationalClass γ hγ
  have hg : (σ).IsGeometricallyConjugate aγ.representative.val γ :=
    Quotient.exact (Quotient.out_eq aγ)
  change (⟨aγ, regularAdelicClassOf D aγ γ hg⟩ : Sigma (RegularAdelicClass D)) = ⟨a, b⟩ ↔ _
  constructor
  · intro h
    have ha : a = aγ := (Sigma.mk.inj h).1.symm
    refine ⟨ha.symm ▸ hg, ?_⟩
    subst a
    exact (regularAdelicClassOf_eq_iff D _ b γ hg).mp (eq_of_heq (Sigma.mk.inj h).2)
  · rintro ⟨h, hf⟩
    have ha : a = aγ :=
      (Quotient.out_eq a).symm.trans (Quotient.sound h)
    subst a
    exact congrArg (Sigma.mk aγ) ((regularAdelicClassOf_eq_iff D _ b γ hg).mpr hf)

variable [IsScalarTower E K A] [IsScalarTower ℚ K A]
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The number of rational classes above a specified adelic index is the
relative Hasse multiplicity of any regular rational lift. -/
def RegularAdelicLiftMultiplicityStatement {E K A : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
    [IsScalarTower E K A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : Prop :=
  ∀ (a : RegularRationalStableClass D) (b : RegularAdelicClass D a)
    (r : RegularAdelicLift D a b), IsRegularRational D r.val →
    Nat.card (RegularAdelicRationalClasses D a.representative.val
      (Quotient.out b).val.1 (Quotient.out b).val.2) = relativeHasseMultiplicity D r.val

theorem regularAdelicLiftMultiplicity : RegularAdelicLiftMultiplicityStatement D C := by
  intro a b r hr
  have h : RegularAdelicRationalClasses D a.representative.val
      (Quotient.out b).val.1 (Quotient.out b).val.2 ≃
      RegularAdelicRationalClasses D r.val (γr r.val) (γf r.val) := by
    apply Quotient.congr (Equiv.subtypeEquivRight fun z =>
      and_congr ⟨r.property.1.symm.trans, r.property.1.trans⟩
        (and_congr ⟨fun hz => hz.trans r.property.2.1.symm, fun hz => hz.trans r.property.2.1⟩
          ⟨fun hz => hz.trans r.property.2.2.symm, fun hz => hz.trans r.property.2.2⟩))
    exact fun _ _ => Iff.rfl
  exact (Nat.card_congr h).trans (regularAdelicHasseMultiplicity D C r.val hr)

end Langlands.Shimura.KottwitzGlobal
