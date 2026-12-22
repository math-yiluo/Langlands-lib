import Langlands.Stabilization.Global.HeckeWeights
import Langlands.Automorphic.Unramified.HeckeCharacterRigidityStatement
import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # Simple endoscopic data over a fixed parameter class -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i w

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z X : HeckeStage F}
  {E : Type i} {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}

/-- The signed constant coefficient of the standard Satake polynomial
agrees with the unramified determinant character. -/
def HeckeParameter.HasDeterminant (P : HeckeParameter Z K A N)
    (ψ : LinearParameters A N) (η : HeckeCharacter F) : Prop :=
  ∀ᶠ v in cofinite, η.IsUnramifiedAt v ∧
    ∀ (π : (FiniteCompletion F v)ˣ),
      Valued.v (π : FiniteCompletion F v) = WithZero.exp (-1 : ℤ) →
      ∀ w : FinitePlacesAbove K v,
        (-1 : ℂ) ^ N * (LinearParameters.polynomial (P.finite w.val)
          (Ideal.absNorm w.val.asIdeal) ψ).coeff 0 = (η.finiteComponent v π : ℂ)

/-- The determinant on the standard summand of the endoscopic subgroup
over Frobenius. Only the unramified embedding is used here. -/
def HeckeTransfer.HasDeterminant (T : HeckeTransfer X.U X.D Z.U Z.D)
    (P : HeckeParameter Z K A N) (η : HeckeCharacter F) : Prop :=
  ∀ᶠ v in cofinite, η.IsUnramifiedAt v ∧
    ∀ (π : (FiniteCompletion F v)ˣ),
      Valued.v (π : FiniteCompletion F v) = WithZero.exp (-1 : ℤ) →
      ∀ (hv : v ∉ T.bad) (x : FrobeniusLift (Z.U.L v).toMatrixLGroup),
        (x.val, frobenius) ∈ (T.embedding v hv).datum.group →
        ∀ w : FinitePlacesAbove K v,
          let j := P.std.index v (fun h => hv (T.target h)) w
          Matrix.det ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j) =
            (η.finiteComponent v π : ℂ)

namespace HeckeSystem.SimpleFamily
variable (J : B.SimpleFamily P C' L a)

/-- The character and the type of the dual group distinguish the simple
data. Only the trivial character at even degree can occur twice. -/
structure Determinants where
  η : J.simple → HeckeCharacter F
  quadratic : ∀ e, η e ^ 2 = 1
  orthogonal : J.simple → Bool
  distinguish : Function.Injective fun e => (η e, orthogonal e)
  unique : ∀ e f, η e = η f → (η e ≠ 1 ∨ Odd N) → e = f
  image : ∀ e, (B.M e.val).T.HasDeterminant P (η e)

/-- Vanishing on the entire transferred class, including all radii. -/
structure Excluded (ψ : LinearParameters A N) (e : J.simple) : Prop where
  outside : P.c ψ ∉ Set.range (B.M e.val).T.transfer.val
  empty : ∀ t, J.fibre t (P.c ψ) e = ∅
  components : ∀ C, (B.Y e.val).component (B.M e.val).T.transfer.val C (P.c ψ) = 0
  invariant : P.form (B.M e.val).T.transfer.val (J.invariant e) ψ = 0
  stable : B.contribution P id C' ψ e.val = 0
  trace : ∀ t Y, J.traced t (P.c ψ) e.val Y = 0

/-- A finite set containing all the simple data whose discrete fibres
over the parameter are nonempty. -/
def CoversParameter (ψ : LinearParameters A N) (U : Finset J.simple) : Prop :=
  ∀ e, e ∉ U → J.fibre (P.t ψ) (P.c ψ) e = ∅

end HeckeSystem.SimpleFamily

/-- Arthur (3.4.6)–(3.4.7) and the bound on the simple support. For the
unitary comparison one can use the pair of embeddings directly. -/
def HeckeDeterminantStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    {E : Type i} {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
    (J : B.SimpleFamily P C' L a) (ψ : LinearParameters A N),
    (∀ (D : J.Determinants) (ηψ : HeckeCharacter F), P.HasDeterminant ψ ηψ →
      (∀ e, D.η e ≠ ηψ → J.Excluded ψ e) ∧
      ∃ U : Finset J.simple, (∀ e, e ∈ U ↔ D.η e = ηψ) ∧ U.card ≤ 2 ∧
        ((ηψ ≠ 1 ∨ Odd N) → U.card ≤ 1) ∧
        J.CoversParameter ψ U) ∧
    (Nonempty (J.simple ↪ Bool) →
      ∃ U : Finset J.simple, U.card ≤ 2 ∧ J.CoversParameter ψ U)

end Langlands.Stabilization.Global
