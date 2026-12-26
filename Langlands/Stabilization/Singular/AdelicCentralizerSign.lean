import Langlands.Stabilization.Singular.CentralizerSign
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.Global.NumberFieldAdeleTensorNorm

/-! # Evaluation of centralizer signs and the rational product -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.GaloisPointComparison
open NumberField IsDedekindDomain Geometric.Descent Global Elliptic
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {K : Type} [Field K] [Algebra F K]

/-- Evaluate an adelic point and regard it as a section over the new base. -/
def adelicSection (G : GroupScheme (Spec (CommRingCat.of F))) (p : Adeles F →ₐ[F] K) :
    AdelicGroupPoints F G →* rationalPoints (baseChanged F K G) :=
  (baseChangeCoeffEquiv F K G).symm.toMonoidHom.comp (Lie.affineMap G p)

/-- The connected centralizer of the evaluated section supplies the local sign. -/
def signAt [CharZero K] (hG : IsConnectedReductive G) (a₁ : AdelicGroupPoints F G)
    (p : Adeles F →ₐ[F] K) : ℤˣ :=
  centralizerSign (connectedReductiveFieldExtensionStatement F K G hG) (adelicSection G p a₁)

/-- The finite-place product is required to have finite multiplicative support. -/
def HasAdelicCentralizerSign (hG : IsConnectedReductive G) (a₁ : AdelicGroupPoints F G)
    (ε : ℤˣ) : Prop :=
  let e := fun v => signAt hG a₁ (adeleFiniteEvaluation F v)
  let a := fun w => signAt hG a₁ (adeleInfiniteEvaluation F w)
  (Function.mulSupport e).Finite ∧ (∏ᶠ v, e v) * ∏ w, a w = ε

/-- Conjugacy of evaluated sections, invariance of their signs in the connected
case and the sign product on the adelic conjugacy class of a rational point. -/
def AdelicCentralizerSignStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G),
    (∀ (K : Type) [Field K] [Algebra F K] [CharZero K] (p : Adeles F →ₐ[F] K),
      (∀ x : rationalPoints G,
        adelicSection G p (extendSection F G (Adeles F) x) = rationalExtend F K G x) ∧
      ∀ a₁ a₂ : AdelicGroupPoints F G, IsConj a₁ a₂ →
        let h := connectedReductiveFieldExtensionStatement F K G hG
        IsConj (adelicSection G p a₁) (adelicSection G p a₂) ∧
        (IsConnectedReductive (fullCentralizer h (adelicSection G p a₁)).group →
          signAt hG a₂ p = signAt hG a₁ p)) ∧
    ∀ x : rationalPoints G, IsConnectedReductive (fullCentralizer hG x).group →
      ∀ a₁ : AdelicGroupPoints F G, IsConj (extendSection F G (Adeles F) x) a₁ →
        HasAdelicCentralizerSign hG a₁ 1

end Langlands.Stabilization.Singular
