import Langlands.Endoscopy.CoTempered.MixedCharacter
import Langlands.Endoscopy.CoTempered.MixedEndpoint
import Langlands.Endoscopy.CoTempered.JacquetSpectrum
import Langlands.Endoscopy.ECR.EvenStandard

/-! # Positive Jacquet modules of the mixed standard quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR MixedEndpoint
universe w v a i o r g₀ r₀ g f
namespace MixedTail
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}

/-- Apply the operators in order of increasing length `d+2, …, d+2*l`. -/
def rise {U : Type a} (J : ℕ → Module.End ℕ (U →₀ ℕ)) (d : ℕ) : ℕ → Module.End ℕ (U →₀ ℕ)
  | 0 => 1
  | l+1 => J (d+2*(l+1)) * rise J d l

/-- Realization of the predecessor in Theorem C.4.4(2). `L` induces by the
positive mixed segment. The last two fields identify its standard quotient
as a constituent and commute the higher Jacquet operators past the segment. -/
structure Data (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (σ : X.Rep)
    (L : Module.End ℕ (X.U →₀ ℕ)) where
  top : X.Top.{w,v,a,i,o,r} σ C.ρ C.d
  P : PreviousDerivative (X.jac C.ρ C.d) (X.code σ) C.m
  adjoint : Module.End ℕ (X.U →₀ ℕ)
  cusp : CuspidalDerivative (X.jac C.ρ C.d) adjoint
  s : X.Rep
  r : X.Rep
  pairs : EvenRestriction X.system X.code P s r C.ρ C.d
  G : LocalGroup.{g}
  standard : ∀ π : X.Rep, X.param π = C.afterEven → StandardModule.{g,f} G.X
  E : EvenStandard.{g₀,r₀,g,f} X.system X.code P r C.afterEven G standard
  occurs : ∀ π h (z : LocalGroup.Irr.{g,f} G), z.val = (standard π h).label →
    L (atom (X.code π)) (E.tgt z) ≠ 0
  commute : ∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 → ∀ v,
    X.jac C.ρ e (L v) = L (X.jac C.ρ e v)

/-- The divided derivative with integer multiplicities, together with the
standard modules used to read its tempered tail. -/
def Data.even {X : JacquetSpectrum.{w,v,a} W} {C : StarChain φ p} {σ : X.Rep}
    {L : Module.End ℕ (X.U →₀ ℕ)} (D : Data.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L) :
    C.EvenData.{w,v,g,f} X.system := ⟨D.G,D.E.derivative,D.standard⟩

/-- The positive Jacquet string for case (4c), with undivided multiplicities. -/
def word (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (σ : X.Rep) : X.U →₀ ℕ :=
  rise (X.jac C.ρ) C.d ((C.t-C.d)/2) (X.power C.ρ C.d σ (C.m-1))

end MixedTail
open MixedTail

/-- The realized predecessor gives the even rule. After the ascending
string the Jacquet module is bounded by the standard module on the final
tempered label, with the factorial from the first undivided derivative. -/
def MixedTailStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (σ : X.Rep)
    (L : Module.End ℕ (X.U →₀ ℕ)) (D : Data.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L),
    X.system.Criterion → X.param σ = φ → D.even.Rule σ ∧
    (C.CaseC → X.system.deriv C.ρ C.d σ = none → ∀ π τ : X.Rep,
      D.even.Tail σ π → C.ascendTail X.system π = some τ →
      word X C σ ≤ (C.m-1).factorial • L (atom (X.code τ)))

end Langlands.Endoscopy.CoTempered
