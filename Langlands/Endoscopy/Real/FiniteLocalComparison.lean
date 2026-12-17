import Langlands.Endoscopy.Real.ArthurFinitePlace
import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Endoscopy.WhittakerTwist
import Langlands.BaseChange.TwistedCharacter.Basic

/-! # Finite matching tests and the local reduction for Arthur's auxiliary places -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real

open Parameter.GlobalGL MeasureTheory HarmonicAnalysis SimultaneousTransfer

universe u v w p q r t

section Tests

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Input for constructing a pair. The Whittaker operator is on the module before
passing to the quotient. The stable form is supplied on the orbital quotient. -/
structure PinnedTransfer (θ : G ≃* G) where
  M : Type v
  [addM : AddCommGroup M]
  [moduleM : Module ℂ M]
  standard : Representation ℂ G M
  U : Subgroup G
  ψ : U →* ℂˣ
  functional : Whittaker.functionals U ψ standard
  twist : WhittakerTwist θ standard functional
  V : Type w
  [addV : AddCommGroup V]
  [moduleV : Module ℂ V]
  π : Representation ℂ G V
  admissible : IsAdmissible π
  projection : M →ₗ[ℂ] V
  onto : Function.Surjective projection
  equivariant : ∀ g x, projection (standard g x) = π g (projection x)
  op : V ≃ₗ[ℂ] V
  descends : ∀ x, op (projection x) = projection (twist.op x)
  μ : @Measure G (borel G)
  haar : letI := borel G; μ.IsHaarMeasure
  source : Tests.{q,r}
  target : Tests.{q,r}
  matching : Matching source target
  realize : source.Test →ₗ[ℂ] SchwartzBruhat G
  stable : target.Q →ₗ[ℂ] ℂ
  X : Type p
  [addX : AddCommGroup X]
  [moduleX : Module ℂ X]
  left : X →ₗ[ℂ] source.Test
  right : X →ₗ[ℂ] target.Test
  rows : ∀ x j, target.orbital j.val (right x) = matching.row j (left x)

attribute [instance] PinnedTransfer.addV PinnedTransfer.moduleV PinnedTransfer.addX
  PinnedTransfer.moduleX

/-- Pull back the trace of the integrated action composed with the descended
operator and the stable distribution to the two components of a matching test. -/
def PinnedTransfer.forms {θ : G ≃* G} (D : PinnedTransfer θ) : LocalFormPair.{p} := by
  letI := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI := D.haar
  exact LocalFormPair.ofTransfer
    ((BaseChange.twistedDistribution D.μ D.π D.admissible D.op.toLinearMap).comp
      (D.realize.comp D.left)) D.stable (D.target.classOf.comp D.right)

end Tests

namespace ArthurPlace

variable {K : Type u} [Field K] [TopologicalSpace K] {N : ℕ}

/-- Deletion of precisely one paired plane, keeping the characters and part labels. -/
def RemovesPlane (D : Coordinates K N) {m : ℕ} (R : Coordinates K m) : Prop :=
  m + 2 = N ∧ m < N ∧ ∃ i, D.mate i ≠ i ∧
    ∃ e : Fin m ≃ {j : Fin N // j ≠ i ∧ j ≠ D.mate i},
      ∀ a, R.χ a = D.χ (e a).val ∧ R.symplectic a = D.symplectic (e a).val ∧
        (e (R.mate a)).val = D.mate (e a).val

/-- One common contraction of matching tests, with separate descent formulas. -/
def Descends (D : Coordinates K N) (P : LocalFormPair.{p})
    (Q : ∀ m, Coordinates K m → LocalFormPair.{q}) : Prop :=
  Infinite D.Centralizer → ∃ m, ∃ R : Coordinates K m, RemovesPlane D R ∧
    ∃ T : P.Test →ₗ[ℂ] (Q m R).Test,
      P.twisted = (Q m R).twisted.comp T ∧ P.stable = (Q m R).stable.comp T

/-- The comparison is required for the strictly smaller data left by deletion. -/
def LowerIdentities (D : Coordinates K N)
    (Q : ∀ m, Coordinates K m → LocalFormPair.{q}) : Prop :=
  ∀ m, m < N → ∀ R : Coordinates K m, RemovesPlane D R →
    (Q m R).twisted = (Q m R).stable

/-- Characteristic two of the residue field. The local field itself has characteristic zero
in the localization below. -/
def Dyadic (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ringChar (IsLocalRing.ResidueField (ValuativeRel.valuation K).integer) = 2

/-- The complete normalized comparisons at simple orthogonal data with a composite
parameter. The degree-three inputs distinguish odd and even residue characteristic. -/
structure SmallCases [ValuativeRel K] (D : Coordinates K N) (P : LocalFormPair) : Prop where
  two : D.Residual → N = 2 → ∀ x, P.twisted x = P.stable x
  three : D.Residual → N = 3 → ¬ Dyadic K → ∀ x, P.twisted x = P.stable x
  threeDyadic : D.Residual → N = 3 → Dyadic K → ∀ x, P.twisted x = P.stable x

end ArthurPlace

open ArthurPlace

/-- Conditional finite-place comparison on all the available matching tests. -/
def ArthurLocalComparisonStatement : Prop :=
  ArthurCharacterBoundStatement.{u} → ArthurFinitePlaceStatement.{u,v,w} →
  ∀ {C : CuspidalData.{v}} {φ : FormalSum C.Class} {N : ℕ}
    (L : ArthurPlace.Localization.{u,v,w} C φ N) (P : LocalFormPair.{p})
    (Q : ∀ m, Coordinates L.K m → LocalFormPair.{q}),
    1 < N → Descends L.coords P Q → LowerIdentities L.coords Q → SmallCases L.coords P →
    P.twisted = P.stable

/-- Specialize to the pinned inverse transpose at an Arthur place. -/
example (comparison : ArthurLocalComparisonStatement.{u,v,w,p,q})
    (count : ArthurCharacterBoundStatement.{u}) (bound : ArthurFinitePlaceStatement.{u,v,w})
    {C : CuspidalData.{v}} {φ : FormalSum C.Class} {N : ℕ}
    (L : ArthurPlace.Localization.{u,v,w} C φ N)
    [T2Space (GeneralLinear N L.K)] [LocallyCompactSpace (GeneralLinear N L.K)]
    [TotallyDisconnectedSpace (GeneralLinear N L.K)]
    (D : PinnedTransfer.{u,v,w,p,r,t} (glTwist (1 : L.K ≃ₐ[L.K] L.K) N (one_mul _)))
    (Q : ∀ m, Coordinates L.K m → LocalFormPair.{q})
    (hN : 1 < N) (descent : Descends L.coords D.forms Q)
    (lower : LowerIdentities L.coords Q) (small : SmallCases L.coords D.forms) :
    D.forms.twisted = D.forms.stable :=
  comparison count bound L D.forms Q hN descent lower small

end Langlands.Endoscopy.Real
