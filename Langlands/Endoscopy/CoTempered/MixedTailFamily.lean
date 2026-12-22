import Langlands.Endoscopy.CoTempered.MixedTail
import Langlands.Endoscopy.CoTempered.MixedCharacterFamily

/-! # Positive Jacquet modules for a family closed under full derivatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR MixedEndpoint
universe w v a i o r g₀ r₀ g f
namespace MixedTail
variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}

/-- A family of tempered occurrences preserved by positive full derivatives. -/
structure Scope (X : JacquetSpectrum.{w,v,a} W) where
  mem : X.Rep → Prop
  closed : ∀ π τ b d, mem π → 2 ≤ d → X.system.deriv b d π = some τ → mem τ

/-- The smaller spectrum has the same ambient classes and Jacquet operators. -/
def Scope.spectrum {X : JacquetSpectrum.{w,v,a} W} (A : Scope X) :
    JacquetSpectrum.{w,v,a} W where
  Rep := {τ // A.mem τ}
  param τ := X.param τ.val
  gen τ := X.gen τ.val
  U := X.U
  code := ⟨fun τ => X.code τ.val, fun _ _ h => Subtype.ext (X.code.injective h)⟩
  jac := X.jac

/-- Realization of the predecessor in Theorem C.4.4(2). `L` induces by the
positive mixed segment. The last two fields identify its standard quotient
as a constituent and commute the higher Jacquet operators past the segment. -/
structure FamilyData (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (σ : X.Rep)
    (L : Module.End ℕ (X.U →₀ ℕ)) where
  top : X.Top.{w,v,a,i,o,r} σ C.ρ C.d
  P : PreviousDerivative (X.jac C.ρ C.d) (X.code σ) C.m
  adjoint : Module.End ℕ (X.U →₀ ℕ)
  cusp : CuspidalDerivative (X.jac C.ρ C.d) adjoint
  scope : Scope X
  start : scope.mem σ
  s : scope.spectrum.Rep
  r : scope.spectrum.Rep
  pairs : EvenRestriction scope.spectrum.system scope.spectrum.code (σ := ⟨σ,start⟩) P s r C.ρ C.d
  G : LocalGroup.{g}
  standard : ∀ π : scope.spectrum.Rep, X.param π.val = C.afterEven → StandardModule.{g,f} G.X
  E : EvenStandard.{g₀,r₀,g,f} scope.spectrum.system scope.spectrum.code (σ := ⟨σ,start⟩)
    P r C.afterEven G standard
  occurs : ∀ π h (z : LocalGroup.Irr.{g,f} G), z.val = (standard π h).label →
    L (atom (X.code π.val)) (E.tgt z) ≠ 0
  commute : ∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 → ∀ v,
    X.jac C.ρ e (L v) = L (X.jac C.ρ e v)

/-- The divided derivative with integer multiplicities, together with the
standard modules used to read its tempered tail. -/
def FamilyData.even {X : JacquetSpectrum.{w,v,a} W} {C : StarChain φ p} {σ : X.Rep}
    {L : Module.End ℕ (X.U →₀ ℕ)} (D : FamilyData.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L) :
    C.EvenFamilyData.{w,v,g,f} X.system := ⟨D.G,D.E.derivative,D.scope.mem,D.standard⟩

end MixedTail
open MixedTail

/-- The realized predecessor gives the even rule. After the ascending
string the Jacquet module is bounded by the standard module on the final
tempered label, with the factorial from the first undivided derivative. -/
def MixedTailFamilyStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (σ : X.Rep)
    (L : Module.End ℕ (X.U →₀ ℕ)) (D : FamilyData.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L),
    X.system.Criterion → X.param σ = φ → D.even.Rule σ ∧
    (C.CaseC → X.system.deriv C.ρ C.d σ = none → ∀ π τ : X.Rep,
      D.even.Tail σ π → C.ascendTail X.system π = some τ →
      word X C σ ≤ (C.m-1).factorial • L (atom (X.code τ)))

end Langlands.Endoscopy.CoTempered
