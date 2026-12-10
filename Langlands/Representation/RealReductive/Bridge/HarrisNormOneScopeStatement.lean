import Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent
import Langlands.Representation.RealReductive.ZeroReductiveProjection
import Langlands.Shimura.Unitary.HarrisRealMultiplierPositive

/-! # The real reductive scope of the Harris norm-one group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open NumberField Langlands.Shimura Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The Harris similitude realization is of inner type. -/
theorem isInnerType_harrisSimilitude :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).IsInnerType :=
  letI : Module.Finite ℚ A := D.finite_rat
  connectedRealPointsInnerType _ _ _ (harrisSimilitudeConnectedRealPoints D C)

variable [Module.Finite ℚ A]

/-- The restricted realization on the zero group, identified with the Harris norm-one
slice by `normOneZeroGroupEquiv`. -/
def harrisNormOneRealReductive :
    RealReductiveGroup (SimilitudeAmbient A) (harrisSimilitude D C).zeroGroup :=
  (harrisSimilitude D C).zeroReductive (isInnerType_harrisSimilitude D C)

omit [Module.Finite ℚ A] in
/-- Under the Harris rank alternative the norm-one realization has connected real points,
is topologically connected, and has zero group equal to the whole group. -/
def HarrisNormOneScopeStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  let R := harrisNormOneRealReductive D C
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
    R.IsConnectedRealPoints ∧ ConnectedSpace (harrisSimilitude D C).zeroGroup ∧
      R.zeroGroup = ⊤

end Langlands.RealReductive.Bridge
