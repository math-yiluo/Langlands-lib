import Langlands.Endoscopy.Classification.MultiplicativeActionStatement
import Langlands.Endoscopy.Classification.SignedTensor

/-! # The signed action on the inducing representation -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open scoped TensorProduct Classical
universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace GeneralLinear
variable (L : B.GeneralLinear) (p : B.Presentation x)

abbrev factor (b : B.C.Block) := (L.group (B.C.dim b)).model (L.rep b)
abbrev points (b : B.C.Block) := (L.group (B.C.dim b)).X
abbrev product := FiniteTensor.external fun j => (L.factor (p.gl j)).representation
abbrev tensor := ⨂[ℂ] j, L.factor (p.gl j)

/-- The same model and normalized twist are used at every copy of a block.
Only the appearing labels have to satisfy the twist identities. -/
structure Twists where
  θ : ∀ b, MulAut (L.points b)
  T : ∀ b, L.factor b ≃ₗ[ℂ] L.factor b
  square : ∀ j, Function.Involutive (T (p.gl j))
  intertwine : ∀ j m v, T (p.gl j) ((L.factor (p.gl j)).representation m v) =
    (L.factor (p.gl j)).representation (θ (p.gl j) m) (T (p.gl j) v)

namespace Twists
variable {L p} (U : L.Twists p)

def signed (w : p.Weyl) : L.tensor p ≃ₗ[ℂ] L.tensor p :=
  SignedTensor.action p.gl U.T w.perm w.preserves w.flip

def levi (w : p.Weyl) (c : p.Class) :=
  TensorProduct.congr (U.signed w) (LinearEquiv.refl ℂ ((B.group p.residual).model c.val))

def conjugate (w : p.Weyl) (m : L.Levi p) : L.Levi p :=
  (fun j => SignedTensor.entry (fun b => ⇑(U.θ b)) (SignedTensor.source w.preserves j)
    (w.flip j) (m.1 (w.perm.symm j)), m.2)

end Twists
end GeneralLinear

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators) (p : B.Presentation x)
    (U : R.linear.Twists p)

/-- Representatives chosen independently of the residual component. -/
def SignedLifts : Prop := ∀ w m, (R.lift p w).act m = U.conjugate w m

/-- Scalar comparison on the actual inducing space. -/
def ScalarAt (w : p.Weyl) (a : (B.P p.residual).family.Full) (c : p.Class) (z : ℂ) : Prop :=
  (R.extension p w a c).toLinearMap = z • (U.levi w c).toLinearMap

/-- A left change of representative by `l` contributes `π(l)` to the extension.
Its inverse acts through the original translate on the values of sections. -/
def ChangeCancels (c : p.Class) : Prop :=
  ∀ (w : p.Weyl) (a : (B.P p.residual).family.Full) (l : R.linear.Levi p) v,
    R.linear.inducing p c l (R.extension p w a c (R.translate p w c l⁻¹ v)) =
      R.extension p w a c v

/-- Left multiplication by a residual element, including an outer representative. -/
def ResidualFormula (c : p.Class) (k : (B.packet p.residual).Occ) : Prop :=
  ∀ (w : p.Weyl) (a : (B.P p.residual).family.Full) (ε : (B.group p.residual).X) v,
    R.linear.inducing p c (1, ε) (R.extension p w a c v) =
      (B.packet p.residual).pairing k a • TensorProduct.map (U.signed w).toLinearMap
        (((B.group p.residual).model c.val).representation ε) v

/-- The scalar comparison and the algebraic consequence of identifying the scalar
with the residual character at a fixed occurrence. -/
def LeviSignedStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (U : R.linear.Twists p),
    R.SignedLifts p U → ∀ (c : p.Class), IsAdmissible (R.linear.inducing p c) →
    (R.linear.inducing p c).IsIrreducible →
    (∀ w m v, U.levi w c (R.linear.inducing p c m v) =
      R.linear.inducing p c ((R.lift p w).act m) (U.levi w c v)) ∧
    (∀ w a, ∃ z, R.ScalarAt p U w a c z) ∧ R.ChangeCancels p c ∧
    ∀ k, (B.packet p.residual).toSupport k = c →
      (∀ w a, R.ScalarAt p U w a c ((B.packet p.residual).pairing k a)) →
      R.ResidualFormula p U c k ∧ R.ExtensionMultiplicative p c

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
